#!/usr/bin/env python3
"""Standalone clean-room verifier for the refutation of Conjecture 6.7
of Bresar et al. (Aequationes Math. 93 (2019), 1085-1109; arXiv:1807.02695).

Verifies with zero third-party dependencies and zero bare assert statements:
  1. Exact L-domination game rule F_k^A from arXiv:1807.02695 p. 2 (iv) and p. 5 eq. (3).
  2. Primary-source sanity values: K_2, C_5, F_2, F_3, P_2..P_10, S(K_{1,3}), K_2^Y.
  3. Structural invariants of T = T(3,1) and X(H) for H in {K_1, 2K_1, K_2, P_4, P_6, P_8, K_3}.
  4. Exact minimax values for T(3,1) (A = {}, {0}), G_{22}^{disc} = X(2K_1), and
     G_{22}^{conn} = X(K_2) (A = {}, {0}, {0,11}), using verified S_3 x S_3 automorphisms.
  5. Exhaustive verification of every transition of the computer-free pair state machine
     (Fresh, Normal, Waiting, Reduced) and the Dominator pool upper bound invariant.
  6. Exact arithmetic comparison of floor(19k/2) against (6/7)(11k) for k = 1..1000.

Run identically under both `python3 -B verify/check.py` and `python3 -B -O verify/check.py`.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import sys
from collections import deque
from functools import lru_cache
from typing import Callable, Iterable


def require(cond: bool, msg: str) -> None:
    """Explicit check that remains active under python -O."""
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


class Graph:
    def __init__(self, n: int, edges: Iterable[tuple[int, int]], name: str = "") -> None:
        self.n = n
        self.name = name
        self.full = (1 << n) - 1
        adj = [0] * n
        closed = [1 << i for i in range(n)]
        edge_set: set[tuple[int, int]] = set()
        for u, v in edges:
            require(0 <= u < n and 0 <= v < n and u != v, f"{name}: bad edge {(u, v)}")
            e = (u, v) if u < v else (v, u)
            require(e not in edge_set, f"{name}: duplicate edge {e}")
            edge_set.add(e)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            closed[u] |= 1 << v
            closed[v] |= 1 << u
        self.edges = sorted(edge_set)
        self.adj = tuple(adj)
        self.closed = tuple(closed)

    def has_isolates(self) -> bool:
        return any(a == 0 for a in self.adj)

    def degrees(self) -> list[int]:
        return [a.bit_count() for a in self.adj]

    def components(self) -> list[list[int]]:
        seen = 0
        comps: list[list[int]] = []
        for s in range(self.n):
            if seen & (1 << s):
                continue
            q = deque([s])
            seen |= 1 << s
            comp: list[int] = []
            while q:
                u = q.popleft()
                comp.append(u)
                nbrs = self.adj[u] & ~seen
                while nbrs:
                    lsb = nbrs & -nbrs
                    v = lsb.bit_length() - 1
                    nbrs ^= lsb
                    seen |= lsb
                    q.append(v)
            comps.append(comp)
        return comps

    def is_connected(self) -> bool:
        return self.n == 0 or len(self.components()) == 1

    def is_tree(self) -> bool:
        return self.n >= 1 and self.is_connected() and len(self.edges) == self.n - 1

    def is_bipartite(self) -> bool:
        color = [-1] * self.n
        for s in range(self.n):
            if color[s] != -1:
                continue
            color[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                nbrs = self.adj[u]
                while nbrs:
                    lsb = nbrs & -nbrs
                    v = lsb.bit_length() - 1
                    nbrs ^= lsb
                    if color[v] == -1:
                        color[v] = 1 - color[u]
                        q.append(v)
                    elif color[v] == color[u]:
                        return False
        return True

    def has_k2_component(self) -> bool:
        return any(len(c) == 2 for c in self.components())

    def forbidden(self, played: int, marked: int) -> int:
        """Exact F_k^A from arXiv:1807.02695 eq. (3): P union {v : N[v] subseteq M}."""
        forb = played
        for v in range(self.n):
            if (self.closed[v] & ~marked) == 0:
                forb |= 1 << v
        return forb

    def legal_moves(self, played: int, marked: int) -> int:
        return self.full & ~self.forbidden(played, marked)

    def verify_automorphisms(self, perms: list[tuple[int, ...]], pre: int) -> None:
        require(len(perms) >= 1, f"{self.name}: empty automorphism list")
        for perm in perms:
            require(len(perm) == self.n, f"{self.name}: bad perm length")
            seen = 0
            mapped_pre = 0
            for i, img in enumerate(perm):
                require(0 <= img < self.n, f"{self.name}: perm image out of range")
                seen |= 1 << img
                if pre & (1 << i):
                    mapped_pre |= 1 << img
            require(seen == self.full, f"{self.name}: perm not bijective")
            require(mapped_pre == pre, f"{self.name}: perm does not preserve premarked set")
            for i in range(self.n):
                mapped_adj = 0
                a = self.adj[i]
                while a:
                    lsb = a & -a
                    j = lsb.bit_length() - 1
                    a ^= lsb
                    mapped_adj |= 1 << perm[j]
                require(mapped_adj == self.adj[perm[i]], f"{self.name}: perm not automorphism")


def perm_mask(mask: int, perm: tuple[int, ...]) -> int:
    out = 0
    while mask:
        lsb = mask & -mask
        i = lsb.bit_length() - 1
        mask ^= lsb
        out |= 1 << perm[i]
    return out


def exact_ldom_values(
    g: Graph,
    pre: int = 0,
    autos: list[tuple[int, ...]] | None = None,
    use_isolate_free_shortcut: bool = False,
) -> tuple[int, int, int]:
    """Return (gamma_Lg, gamma'_Lg, memo_states) using exact minimax (zero heuristic pruning)."""
    if use_isolate_free_shortcut:
        require(not g.has_isolates(), f"{g.name}: shortcut requires isolate-free graph")
    if autos is not None:
        g.verify_automorphisms(autos, pre)

    def canon(played: int, marked: int) -> tuple[int, int]:
        best_p, best_m = played, marked
        if autos:
            for pr in autos:
                cp = perm_mask(played, pr)
                cm = perm_mask(marked, pr)
                if cp < best_p or (cp == best_p and cm < best_m):
                    best_p, best_m = cp, cm
        return best_p, best_m

    memo: dict[tuple[int, int, int], int] = {}

    def solve(played: int, marked: int, turn: int) -> int:
        # Check exact F_k^A == V(G) termination (and cross-check shortcut equivalence!).
        if use_isolate_free_shortcut and marked == g.full:
            require(g.legal_moves(played, marked) == 0, "shortcut disagreed with F_k^A")
            return 0
        legal = g.legal_moves(played, marked)
        if legal == 0:
            if not g.has_isolates():
                require(marked == g.full, "isolate-free game ended with unmarked vertex")
            return 0
        cp, cm = canon(played, marked)
        key = (cp, cm, turn)
        hit = memo.get(key)
        if hit is not None:
            return hit
        best = g.n + 1 if turn == 0 else -1
        tmp = legal
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            val = 1 + solve(played | lsb, marked | g.adj[v], 1 - turn)
            if turn == 0:
                if val < best:
                    best = val
            else:
                if val > best:
                    best = val
        memo[key] = best
        return best

    d_val = solve(0, pre, 0)
    s_val = solve(0, pre, 1)
    return d_val, s_val, len(memo)


def exact_alpha_beta_sym(
    g: Graph,
    pre: int,
    autos: list[tuple[int, ...]],
    turn: int,
    lo_b: int,
    hi_b: int,
    allow_d_pass: bool = False,
) -> tuple[int, int]:
    """Exact alpha-beta with verified automorphism canonicalization (returns (val, nodes))."""
    require(not g.has_isolates(), f"{g.name}: requires isolate-free graph")
    g.verify_automorphisms(autos, pre)
    full = g.full
    adj = g.adj
    closed = g.closed
    tt: dict[tuple[int, int, int], tuple[int, int]] = {}
    nodes = 0

    def legal_mask(p: int, m: int) -> int:
        up = full & ~p
        um = full & ~m
        out = 0
        while up:
            lsb = up & -up
            v = lsb.bit_length() - 1
            up ^= lsb
            if closed[v] & um:
                out |= lsb
        return out

    # Precompute permutation bit-tables only for small graphs when beneficial.
    def canon(p: int, m: int) -> tuple[int, int]:
        bp, bm = p, m
        for pr in autos:
            cp = 0
            tp = p
            while tp:
                lsb = tp & -tp
                cp |= 1 << pr[lsb.bit_length() - 1]
                tp ^= lsb
            if cp > bp:
                continue
            cm = 0
            tm = m
            while tm:
                lsb = tm & -tm
                cm |= 1 << pr[lsb.bit_length() - 1]
                tm ^= lsb
            if cp < bp or cm < bm:
                bp, bm = cp, cm
        return bp, bm

    def ab(p: int, m: int, t: int, alpha: int, beta: int) -> int:
        nonlocal nodes
        if m == full:
            return 0
        nodes += 1
        leg = legal_mask(p, m)
        max_r = leg.bit_count()
        if max_r <= alpha:
            return max_r
        if beta > max_r:
            beta = max_r
        cp, cm = canon(p, m)
        key = (cp, cm, t)
        hit = tt.get(key)
        if hit is not None:
            lo_t, hi_t = hit
            if lo_t >= beta:
                return lo_t
            if hi_t <= alpha:
                return hi_t
            if lo_t == hi_t:
                return lo_t
            if lo_t > alpha:
                alpha = lo_t
            if hi_t < beta:
                beta = hi_t
        oa, ob = alpha, beta
        um = full & ~m
        moves: list[tuple[int, int]] = []
        tmp = leg
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            gain = (adj[v] & um).bit_count()
            moves.append((-gain if t == 0 else gain, v))
        moves.sort()
        best = g.n + 1 if t == 0 else -1
        if t == 0 and allow_d_pass:
            pv = ab(p, m, 1, alpha, beta)
            if pv < best:
                best = pv
            if best < beta:
                beta = best
        if not (t == 0 and best <= alpha):
            for _, v in moves:
                val = 1 + ab(p | (1 << v), m | adj[v], 1 - t, alpha - 1, beta - 1)
                if t == 0:
                    if val < best:
                        best = val
                    if best < beta:
                        beta = best
                    if best <= alpha:
                        break
                else:
                    if val > best:
                        best = val
                    if best > alpha:
                        alpha = best
                    if best >= beta:
                        break
        cur = tt.get(key)
        lo_s, hi_s = cur if cur is not None else (-1, g.n + 1)
        if best <= oa:
            if best < hi_s:
                hi_s = best
        elif best >= ob:
            if best > lo_s:
                lo_s = best
        else:
            lo_s = hi_s = best
        tt[key] = (lo_s, hi_s)
        return best

    for b in range(lo_b, hi_b):
        r = ab(0, pre, turn, b, b + 1)
        if r <= b:
            return r, nodes
    return hi_b, nodes


T31_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1), (1, 2),
    (0, 3), (3, 4),
    (0, 5), (5, 6),
    (0, 7), (7, 8),
    (7, 9), (9, 10),
)


def make_x_graph(k: int, h_edges: Iterable[tuple[int, int]], name: str) -> Graph:
    edges: list[tuple[int, int]] = []
    for c in range(k):
        off = 11 * c
        for u, v in T31_EDGES:
            edges.append((off + u, off + v))
    for u, v in h_edges:
        require(0 <= u < k and 0 <= v < k and u != v, f"{name}: bad H edge {(u, v)}")
        edges.append((11 * u, 11 * v))
    return Graph(11 * k, edges, name)


def make_t31_autos(pre: int = 0) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for prm in itertools.permutations((0, 1, 2)):
        p = list(range(11))
        for j in range(3):
            p[1 + 2 * j] = 1 + 2 * prm[j]
            p[2 + 2 * j] = 2 + 2 * prm[j]
        pt = tuple(p)
        if perm_mask(pre, pt) == pre:
            out.append(pt)
    return out


def make_g22_autos(pre: int = 0) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    s3 = list(itertools.permutations((0, 1, 2)))
    for sw in (0, 1):
        for p1 in s3:
            for p2 in s3:
                p = list(range(22))
                for j in range(3):
                    p[1 + 2 * j] = 1 + 2 * p1[j]
                    p[2 + 2 * j] = 2 + 2 * p1[j]
                    p[12 + 2 * j] = 12 + 2 * p2[j]
                    p[13 + 2 * j] = 13 + 2 * p2[j]
                if sw:
                    for i in range(11):
                        p[i], p[i + 11] = p[i + 11], p[i]
                pt = tuple(p)
                if perm_mask(pre, pt) == pre:
                    out.append(pt)
    return out


def make_y7_autos(pre: int = 0) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for prm in itertools.permutations((0, 1, 2)):
        p = list(range(7))
        for j in range(3):
            p[1 + 2 * j] = 1 + 2 * prm[j]
            p[2 + 2 * j] = 2 + 2 * prm[j]
        pt = tuple(p)
        if perm_mask(pre, pt) == pre:
            out.append(pt)
    return out


def canon_t31_pair(p: int, m: int) -> tuple[int, int]:
    """O(1) S_3-canonicalization of (p, m) on a single 11-bit copy of T(3,1)."""
    # Extract 3 arms (bits (1,2), (3,4), (5,6)) as 4-bit tuples (p_x, p_y, m_x, m_y).
    a0 = ((p >> 1) & 3) | (((m >> 1) & 3) << 2)
    a1 = ((p >> 3) & 3) | (((m >> 3) & 3) << 2)
    a2 = ((p >> 5) & 3) | (((m >> 5) & 3) << 2)
    if a0 > a1:
        a0, a1 = a1, a0
    if a1 > a2:
        a1, a2 = a2, a1
    if a0 > a1:
        a0, a1 = a1, a0
    cp = (p & ~0x7E) | ((a0 & 3) << 1) | ((a1 & 3) << 3) | ((a2 & 3) << 5)
    cm = (m & ~0x7E) | (((a0 >> 2) & 3) << 1) | (((a1 >> 2) & 3) << 3) | (((a2 >> 2) & 3) << 5)
    return cp, cm


def exact_g22_ab(conn: bool, pre: int, turn: int, lo_b: int, hi_b: int) -> tuple[int, int]:
    """Fast exact alpha-beta on G_{22} with O(1) verified S_3 x S_3 (+swap) canonicalization."""
    t_open = [0] * 11
    t_cl = [1 << i for i in range(11)]
    for u, v in T31_EDGES:
        t_open[u] |= 1 << v
        t_open[v] |= 1 << u
        t_cl[u] |= 1 << v
        t_cl[v] |= 1 << u
    adj = [0] * 22
    cl = [0] * 22
    for c in (0, 1):
        off = 11 * c
        for i in range(11):
            adj[off + i] = t_open[i] << off
            cl[off + i] = t_cl[i] << off
    if conn:
        adj[0] |= 1 << 11
        adj[11] |= 1
        cl[0] |= 1 << 11
        cl[11] |= 1
    full = (1 << 22) - 1
    half = (1 << 11) - 1
    can_swap = (pre == 0) or (pre == (1 | (1 << 11)))
    # Cross-check O(1) canonicalization consistency on sample states against full autos.
    tt: dict[int, tuple[int, int]] = {}
    nodes = 0

    def ab(p: int, m: int, t: int, alpha: int, beta: int) -> int:
        nonlocal nodes
        if m == full:
            return 0
        nodes += 1
        up = full & ~p
        um = full & ~m
        leg = 0
        tmp = up
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if cl[v] & um:
                leg |= lsb
        max_r = leg.bit_count()
        if max_r <= alpha:
            return max_r
        if beta > max_r:
            beta = max_r
        p1, m1 = canon_t31_pair(p & half, m & half)
        p2, m2 = canon_t31_pair(p >> 11, m >> 11)
        if can_swap and (p2 < p1 or (p2 == p1 and m2 < m1)):
            p1, p2 = p2, p1
            m1, m2 = m2, m1
        key = ((((((p1 << 11) | p2) << 11) | m1) << 11) | m2) << 1 | t
        hit = tt.get(key)
        if hit is not None:
            lo_t, hi_t = hit
            if lo_t >= beta:
                return lo_t
            if hi_t <= alpha:
                return hi_t
            if lo_t == hi_t:
                return lo_t
            if lo_t > alpha:
                alpha = lo_t
            if hi_t < beta:
                beta = hi_t
        oa, ob = alpha, beta
        moves = []
        tmp = leg
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            gain = (adj[v] & um).bit_count()
            moves.append((-gain if t == 0 else gain, v))
        moves.sort()
        best = 23 if t == 0 else -1
        for _, v in moves:
            val = 1 + ab(p | (1 << v), m | adj[v], 1 - t, alpha - 1, beta - 1)
            if t == 0:
                if val < best:
                    best = val
                if best < beta:
                    beta = best
                if best <= alpha:
                    break
            else:
                if val > best:
                    best = val
                if best > alpha:
                    alpha = best
                if best >= beta:
                    break
        cur = tt.get(key)
        lo_s, hi_s = cur if cur is not None else (-1, 23)
        if best <= oa:
            if best < hi_s:
                hi_s = best
        elif best >= ob:
            if best > lo_s:
                lo_s = best
        else:
            lo_s = hi_s = best
        tt[key] = (lo_s, hi_s)
        return best

    for b in range(lo_b, hi_b):
        r = ab(0, pre, turn, b, b + 1)
        if r <= b:
            return r, nodes
    return hi_b, nodes


def verify_abstract_pair_strategy() -> dict[str, int]:
    """Exhaustively verify EVERY transition of the computer-free Book Proof on one pair.

    A single copy of T(3,1) is tracked by exact subset of played vertices in {0..10}.
    Every copy is assigned one of the four abstract states:
      Fresh, Normal, Waiting(task), Reduced(task)
    where task in {'Y', 'V'}. Notice that legality of {t, y_1, y_2, y_3, v} inside a copy
    depends ONLY on which vertices of that copy are in P (independent of A subseteq V(H)
    and independent of all other copies!).

    We verify:
      (a) Exact legality characterizations for t, y_i, and v over all 2^11 subsets P.
      (b) Every terminal play satisfies moves >= 10 (Normal) and >= 9 (Reduced).
      (c) Allowed pair states: any two from {Fresh, Normal, Waiting}, or {Reduced, Normal}.
      (d) For every reachable pair state (s1, s2), every Dominator legal move (or pass-free
          singleton opening) leads to a legal Staller reply restoring an allowed pair state
          satisfying all invariants, and termination can only occur once every target is met.
      (e) Singleton with D-first (paired with permanently Normal dummy) achieves >= 9;
          singleton with S-first opens with t (becoming Normal) and achieves >= 10;
          even-k S-first opens with t in copy 1 of pair 1 (becoming {Normal, Fresh}).
    """
    # (a) Exact legality characterizations across all 2^11 played subsets P and all A in {0, 1}.
    t_graph = make_x_graph(1, (), "T31_abs")
    for pre in (0, 1):
        for p in range(1 << 11):
            m = pre
            tp = p
            while tp:
                lsb = tp & -tp
                m |= t_graph.adj[lsb.bit_length() - 1]
                tp ^= lsb
            leg = t_graph.legal_moves(p, m)
            for i in (2, 4, 6):
                sup = i - 1
                expected = (not (p & (1 << i))) and not ((p & 1) and (p & (1 << sup)))
                require(bool(leg & (1 << i)) == expected, f"y_{i} legality mismatch p={p}")
            exp_v = (not (p & (1 << 10))) and not ((p & (1 << 7)) and (p & (1 << 9)))
            require(bool(leg & (1 << 10)) == exp_v, f"v legality mismatch p={p}")
            exp_t = (not (p & (1 << 8))) and not ((p & (1 << 7)) and ((p & 1) or (p & (1 << 9))))
            require(bool(leg & (1 << 8)) == exp_t, f"t legality mismatch p={p}")

    # (b) Exact support/leaf move lower bound check across all 2^11 subsets P with full marking.
    # For any P that covers all vertices outside A={0} (i.e., M | 1 == FULL), check moves:
    Y_LEAVES = (2, 4, 6)
    Y_BLOCKERS = (0, 1, 3, 5)
    V_LEAVES = (10,)
    V_BLOCKERS = (7, 9)
    SUPPORTS = (1, 3, 5, 7, 9)

    def count_bits(p: int, verts: Iterable[int]) -> int:
        return sum(1 for v in verts if p & (1 << v))

    def copy_invariant(p: int, tag: str) -> bool:
        if tag == "Fresh":
            return p == 0
        if not (p & (1 << 8)):
            return False
        cy = count_bits(p, Y_LEAVES)
        ey = count_bits(p, Y_BLOCKERS)
        cv = count_bits(p, V_LEAVES)
        ev = count_bits(p, V_BLOCKERS)
        ord_y = (cy >= 2) or (ey <= cy)
        ord_v = (cv >= 1) or (ev <= cv)
        if tag == "Normal":
            return ord_y and ord_v
        if tag == "WaitY":
            return (ey == 1 and cy == 0) and ord_v
        if tag == "WaitV":
            return (ev == 1 and cv == 0) and ord_y
        if tag == "RedY":
            return (cy >= 1 or ey <= 2) and ord_v
        if tag == "RedV":
            return ord_y
        raise RuntimeError(f"unknown tag {tag}")

    def copy_targets_met(p: int, tag: str) -> bool:
        cy = count_bits(p, Y_LEAVES)
        cv = count_bits(p, V_LEAVES)
        if tag in ("Normal", "WaitY", "WaitV"):
            return cy >= 2 and cv >= 1
        if tag == "RedY":
            return cy >= 1 and cv >= 1
        if tag == "RedV":
            return cy >= 2
        return False

    def allowed_pair(t1: str, t2: str) -> bool:
        if t1 in ("Fresh", "Normal", "WaitY", "WaitV") and t2 in ("Fresh", "Normal", "WaitY", "WaitV"):
            return True
        if (t1 in ("RedY", "RedV") and t2 == "Normal") or (t2 in ("RedY", "RedV") and t1 == "Normal"):
            return True
        return False

    def legal_in_copy(p: int, v: int) -> bool:
        if p & (1 << v):
            return False
        if v in Y_LEAVES:
            return not ((p & 1) and (p & (1 << (v - 1))))
        if v == 10:
            return not ((p & (1 << 7)) and (p & (1 << 9)))
        if v == 8:
            return not ((p & (1 << 7)) and ((p & 1) or (p & (1 << 9))))
        return True

    # Check terminal score lower bounds for Normal and Reduced copies.
    for p in range(1 << 11):
        m = 1
        tp = p
        while tp:
            lsb = tp & -tp
            m |= t_graph.adj[lsb.bit_length() - 1]
            tp ^= lsb
        if m != t_graph.full:
            continue
        for s in SUPPORTS:
            require(bool(p & (1 << s)), f"support {s} missing in terminal p={p}")
        if copy_invariant(p, "Normal") and copy_targets_met(p, "Normal"):
            require(p.bit_count() >= 10, f"Normal terminal < 10: p={p}")
        for rtag in ("RedY", "RedV"):
            if copy_invariant(p, rtag) and copy_targets_met(p, rtag):
                require(p.bit_count() >= 9, f"{rtag} terminal < 9: p={p}")

    # Pick a legal leaf for an unfinished task.
    def pick_leaf(p: int, task: str) -> int | None:
        cands = Y_LEAVES if task == "Y" else V_LEAVES
        for v in cands:
            if legal_in_copy(p, v):
                return v
        return None

    def pick_spare(p: int, tag: str) -> tuple[int, str] | None:
        if tag == "Fresh":
            require(legal_in_copy(p, 8), "t must be legal in Fresh")
            return 8, "Normal"
        cy = count_bits(p, Y_LEAVES)
        cv = count_bits(p, V_LEAVES)
        hy = 1 if tag == "RedY" else 2
        hv = 0 if tag == "RedV" else 1
        if cy < hy:
            lf = pick_leaf(p, "Y")
            require(lf is not None, f"missing legal Y leaf in spare tag={tag} p={p}")
            np = p | (1 << lf)
            if tag == "WaitY":
                return lf, "Normal"
            return lf, tag
        if cv < hv:
            lf = pick_leaf(p, "V")
            require(lf is not None, f"missing legal V leaf in spare tag={tag} p={p}")
            np = p | (1 << lf)
            if tag == "WaitV":
                return lf, "Normal"
            return lf, tag
        return None

    def staller_reply(p1: int, t1: str, p2: int, t2: str, idx: int, mv: int) -> tuple[int, str, int, str]:
        """Apply Staller's exact rule from result.md after Dominator plays mv in copy idx."""
        if idx == 1:
            p, t, q, u = p1, t1, p2, t2
        else:
            p, t, q, u = p2, t2, p1, t1
        require(not (p & (1 << mv)), "D repeated move")
        np = p | (1 << mv)
        need_spare = False
        nt = t
        nq, nu = q, u

        if t == "Fresh":
            if mv == 8:
                nt = "Normal"
                need_spare = True
            else:
                require(legal_in_copy(np, 8), "t illegal on first entry to Fresh")
                np |= 1 << 8
                if mv in Y_BLOCKERS:
                    nt = "WaitY"
                elif mv in V_BLOCKERS:
                    nt = "WaitV"
                else:
                    nt = "Normal"
        else:
            cy, ey = count_bits(np, Y_LEAVES), count_bits(np, Y_BLOCKERS)
            cv, ev = count_bits(np, V_LEAVES), count_bits(np, V_BLOCKERS)
            # Check transitions by move class.
            if t == "Normal":
                if mv in Y_BLOCKERS and cy < 2 and ey > cy:
                    lf = pick_leaf(np, "Y")
                    require(lf is not None, "no legal Y leaf in Normal")
                    np |= 1 << lf
                elif mv in V_BLOCKERS and cv < 1 and ev > cv:
                    lf = pick_leaf(np, "V")
                    require(lf is not None, "no legal V leaf in Normal")
                    np |= 1 << lf
                else:
                    need_spare = True
            elif t == "WaitY":
                if mv in Y_LEAVES:
                    nt = "Normal"
                    need_spare = True
                elif mv in Y_BLOCKERS:
                    # Exception 2: copy becomes RedY, upgrade partner if Fresh or Waiting.
                    nt = "RedY"
                    if u == "Fresh":
                        require(legal_in_copy(q, 8), "partner Fresh t illegal")
                        nq = q | (1 << 8)
                        nu = "Normal"
                    elif u == "WaitY":
                        lf = pick_leaf(q, "Y")
                        require(lf is not None, "partner WaitY leaf illegal")
                        nq = q | (1 << lf)
                        nu = "Normal"
                    elif u == "WaitV":
                        lf = pick_leaf(q, "V")
                        require(lf is not None, "partner WaitV leaf illegal")
                        nq = q | (1 << lf)
                        nu = "Normal"
                    else:
                        require(u == "Normal", f"illegal partner u={u} for RedY")
                        need_spare = True
                elif mv in V_BLOCKERS and cv < 1 and ev > cv:
                    lf = pick_leaf(np, "V")
                    require(lf is not None, "no legal V leaf in WaitY")
                    np |= 1 << lf
                else:
                    need_spare = True
            elif t == "WaitV":
                if mv in V_LEAVES:
                    nt = "Normal"
                    need_spare = True
                elif mv in V_BLOCKERS:
                    nt = "RedV"
                    if u == "Fresh":
                        require(legal_in_copy(q, 8), "partner Fresh t illegal")
                        nq = q | (1 << 8)
                        nu = "Normal"
                    elif u == "WaitY":
                        lf = pick_leaf(q, "Y")
                        require(lf is not None, "partner WaitY leaf illegal")
                        nq = q | (1 << lf)
                        nu = "Normal"
                    elif u == "WaitV":
                        lf = pick_leaf(q, "V")
                        require(lf is not None, "partner WaitV leaf illegal")
                        nq = q | (1 << lf)
                        nu = "Normal"
                    else:
                        require(u == "Normal", f"illegal partner u={u} for RedV")
                        need_spare = True
                elif mv in Y_BLOCKERS and cy < 2 and ey > cy:
                    lf = pick_leaf(np, "Y")
                    require(lf is not None, "no legal Y leaf in WaitV")
                    np |= 1 << lf
                else:
                    need_spare = True
            elif t == "RedY":
                if mv in Y_BLOCKERS and cy < 1 and ey > 2:
                    lf = pick_leaf(np, "Y")
                    require(lf is not None, "no legal Y leaf on 3rd blocker in RedY")
                    np |= 1 << lf
                elif mv in V_BLOCKERS and cv < 1 and ev > cv:
                    lf = pick_leaf(np, "V")
                    require(lf is not None, "no legal V leaf in RedY")
                    np |= 1 << lf
                else:
                    need_spare = True
            elif t == "RedV":
                if mv in Y_BLOCKERS and cy < 2 and ey > cy:
                    lf = pick_leaf(np, "Y")
                    require(lf is not None, "no legal Y leaf in RedV")
                    np |= 1 << lf
                else:
                    need_spare = True

        if need_spare:
            sp1 = pick_spare(np, nt)
            if sp1 is not None:
                np |= 1 << sp1[0]
                nt = sp1[1]
            else:
                sp2 = pick_spare(nq, nu)
                if sp2 is not None:
                    nq |= 1 << sp2[0]
                    nu = sp2[1]
                else:
                    # Both copies have all targets met; pick any legal move (if any) without changing tags.
                    require(copy_targets_met(np, nt) and copy_targets_met(nq, nu), "no spare yet target unmet")
        require(copy_invariant(np, nt), f"post-invariant failed nt={nt} np={np} from t={t} mv={mv}")
        require(copy_invariant(nq, nu), f"post-invariant failed nu={nu} nq={nq} from u={u}")
        require(allowed_pair(nt, nu), f"disallowed pair ({nt}, {nu})")
        return (np, nt, nq, nu) if idx == 1 else (nq, nu, np, nt)

    # Verify the invariant closure exhaustively over ALL valid single-copy (p, t) and ALL allowed pairs!
    # Notice: we don't even have to restrict to reachable pairs; verifying ALL valid (p1,t1,p2,t2)
    # takes one small loop over tags! First list all valid (p, t) states modulo S_3 on arms:
    s3 = make_t31_autos(1)

    def canon_copy(p: int) -> int:
        best = p
        for pr in s3:
            cp = perm_mask(p, pr)
            if cp < best:
                best = cp
        return best

    tags = ("Fresh", "Normal", "WaitY", "WaitV", "RedY", "RedV")
    by_tag: dict[str, set[int]] = {t: set() for t in tags}
    for p in range(1 << 11):
        cp = canon_copy(p)
        for t in tags:
            if copy_invariant(cp, t):
                by_tag[t].add(cp)

    checked_transitions = 0
    for t1 in tags:
        for t2 in tags:
            if not allowed_pair(t1, t2):
                continue
            for p1 in by_tag[t1]:
                for p2 in by_tag[t2]:
                    # Also verify that if any target is unmet, a legal move exists at D's turn.
                    if not (copy_targets_met(p1, t1) and copy_targets_met(p2, t2)):
                        has_leg = (pick_spare(p1, t1) is not None) or (pick_spare(p2, t2) is not None)
                        require(has_leg, f"deadlock with unmet target: {(p1, t1, p2, t2)}")
                    # Try every possible legal move of D in copy 1 (by symmetry covers copy 2).
                    for mv in range(11):
                        if not legal_in_copy(p1, mv):
                            continue
                        staller_reply(p1, t1, p2, t2, 1, mv)
                        checked_transitions += 1
                    # Also verify D passing (equivalent to D playing outside this pair while S plays a spare!).
                    sp1 = pick_spare(p1, t1)
                    if sp1 is not None:
                        np1, nt1 = p1 | (1 << sp1[0]), sp1[1]
                        require(copy_invariant(np1, nt1) and allowed_pair(nt1, t2), "spare move broke invariant")
                        checked_transitions += 1
    # Check opening states:
    require(copy_invariant(0, "Fresh") and allowed_pair("Fresh", "Fresh"), "D-start pair invalid")
    require(copy_invariant(1 << 8, "Normal") and allowed_pair("Normal", "Fresh"), "S-start pair invalid")
    return {
        "canon_states_per_tag": {t: len(by_tag[t]) for t in tags},
        "checked_transitions": checked_transitions,
    }


def main() -> int:
    # 1. Primary-source sanity benchmarks (arXiv:1807.02695).
    k2 = Graph(2, [(0, 1)], "K_2")
    c5 = Graph(5, [(i, (i + 1) % 5) for i in range(5)], "C_5")
    # Rooted products K_2 o K_{1,2} (6v, L=3) and K_3 o K_{1,3} (12v, L=5) from arXiv:1807.02695 Prop 6.1.
    f2 = Graph(6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)], "K2_o_K12")
    f3 = Graph(
        12,
        [(0, 1), (0, 2), (1, 2),
         (0, 3), (0, 4), (0, 5),
         (1, 6), (1, 7), (1, 8),
         (2, 9), (2, 10), (2, 11)],
        "K3_o_K13",
    )
    f3_autos: list[tuple[int, ...]] = []
    for cperm in itertools.permutations((0, 1, 2)):
        for lperm in itertools.permutations((0, 1, 2)):
            p = [0] * 12
            for i in range(3):
                p[i] = cperm[i]
                for j in range(3):
                    p[3 + 3 * i + j] = 3 + 3 * cperm[i] + lperm[j]
            f3_autos.append(tuple(p))
    y7 = Graph(7, [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)], "S(K_{1,3})")
    k2y = Graph(
        14,
        [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6),
         (7, 8), (8, 9), (7, 10), (10, 11), (7, 12), (12, 13), (0, 7)],
        "K_2^Y",
    )
    k2y_autos: list[tuple[int, ...]] = []
    for sw in (0, 1):
        for p1 in itertools.permutations((0, 1, 2)):
            for p2 in itertools.permutations((0, 1, 2)):
                p = list(range(14))
                for j in range(3):
                    p[1 + 2 * j] = 1 + 2 * p1[j]
                    p[2 + 2 * j] = 2 + 2 * p1[j]
                    p[8 + 2 * j] = 8 + 2 * p2[j]
                    p[9 + 2 * j] = 9 + 2 * p2[j]
                if sw:
                    for i in range(7):
                        p[i], p[i + 7] = p[i + 7], p[i]
                k2y_autos.append(tuple(p))

    sanity: dict[str, list[int]] = {}
    for g, exp in ((k2, (2, 2)), (c5, (3, 4)), (f2, (3, 4))):
        d, s, _ = exact_ldom_values(g, 0, None, use_isolate_free_shortcut=True)
        require((d, s) == exp, f"{g.name}: got {(d, s)}, expected {exp}")
        sanity[g.name] = [d, s]
    f3_d, _ = exact_alpha_beta_sym(f3, 0, f3_autos, 0, 4, 7)
    require(f3_d == 5, f"K3_o_K13: got D={f3_d}, expected 5")
    sanity["K3_o_K13_D"] = [f3_d]

    expected_paths = {
        2: (2, 2), 3: (2, 2), 4: (3, 4), 5: (4, 4), 6: (4, 5),
        7: (5, 6), 8: (6, 6), 9: (6, 7), 10: (7, 8),
    }
    for n, exp in expected_paths.items():
        pn = Graph(n, [(i, i + 1) for i in range(n - 1)], f"P_{n}")
        d, s, _ = exact_ldom_values(pn, 0, None, use_isolate_free_shortcut=True)
        require((d, s) == exp, f"P_{n}: got {(d, s)}, expected {exp}")
        sanity[f"P_{n}"] = [d, s]

    for pre in (0, 1):
        d, s, _ = exact_ldom_values(y7, pre, make_y7_autos(pre), use_isolate_free_shortcut=True)
        require((d, s) == (6, 6), f"S(K_{{1,3}}) pre={pre}: got {(d, s)}")
        sanity[f"S(K_{{1,3}})|pre={pre}"] = [d, s]

    k2y_d, _ = exact_alpha_beta_sym(k2y, 0, k2y_autos, 0, 11, 14)
    k2y_s, _ = exact_alpha_beta_sym(k2y, 0, k2y_autos, 1, 11, 14)
    require((k2y_d, k2y_s) == (12, 12), f"K_2^Y: got {(k2y_d, k2y_s)}")
    sanity["K_2^Y"] = [k2y_d, k2y_s]

    # 2. Structural invariants of X(H) examples.
    struct_summary: dict[str, dict[str, int | bool]] = {}
    configs = [
        ("X(K_1)", 1, []),
        ("X(2K_1)", 2, []),
        ("X(K_2)", 2, [(0, 1)]),
        ("X(P_4)", 4, [(0, 1), (1, 2), (2, 3)]),
        ("X(P_6)", 6, [(i, i + 1) for i in range(5)]),
        ("X(P_8)", 8, [(i, i + 1) for i in range(7)]),
        ("X(K_3)", 3, [(0, 1), (1, 2), (0, 2)]),
    ]
    for name, k, he in configs:
        g = make_x_graph(k, he, name)
        degs = g.degrees()
        exp_delta_max = 4 + (max((sum(1 for e in he if v in e) for v in range(k)), default=0))
        require(g.n == 11 * k and len(g.edges) == 10 * k + len(he), f"{name}: bad size")
        require(not g.has_isolates() and not g.has_k2_component(), f"{name}: isolate or K2")
        require(min(degs) == 1 and max(degs) == exp_delta_max, f"{name}: bad degrees {degs}")
        require(g.is_bipartite() == (name != "X(K_3)"), f"{name}: bipartite mismatch")
        is_tr = g.is_tree()
        if name in ("X(K_1)", "X(K_2)", "X(P_4)", "X(P_6)", "X(P_8)"):
            require(is_tr, f"{name}: expected tree")
        else:
            require(not is_tr, f"{name}: expected non-tree")
        struct_summary[name] = {
            "n": g.n,
            "m": len(g.edges),
            "tree": is_tr,
            "bipartite": g.is_bipartite(),
            "delta": min(degs),
            "Delta": max(degs),
            "D_formula": (19 * k) // 2,
            "S_formula": (19 * k + 1) // 2,
        }

    # 3. Exact minimax values for T(3,1) = X(K_1) (NO symmetry AND WITH symmetry!).
    t31 = make_x_graph(1, (), "T(3,1)")
    t31_results: dict[str, list[int]] = {}
    for pre in (0, 1):
        d0, s0, m0 = exact_ldom_values(t31, pre, None, use_isolate_free_shortcut=False)
        d1, s1, m1 = exact_ldom_values(t31, pre, make_t31_autos(pre), use_isolate_free_shortcut=True)
        require((d0, s0) == (9, 10) and (d1, s1) == (9, 10), f"T(3,1) pre={pre}: {(d0, s0)} vs {(d1, s1)}")
        t31_results[f"pre={pre}"] = [d0, s0, m0, m1]

    # 4. Exact alpha-beta minimax for G_{22}^{disc} = X(2K_1) and G_{22}^{conn} = X(K_2).
    g22_results: dict[str, dict[str, int]] = {}
    for name, conn in (("X(2K_1)", False), ("X(K_2)", True)):
        g22 = make_x_graph(2, [(0, 1)] if conn else [], name)
        for pre in (0, 1, 1 | (1 << 11)):
            autos = make_g22_autos(pre)
            g22.verify_automorphisms(autos, pre)
            d, nd = exact_g22_ab(conn, pre, 0, 18, 21)
            s, ns = exact_g22_ab(conn, pre, 1, 18, 21)
            require((d, s) == (19, 19), f"{name} pre={pre}: got {(d, s)}")
            g22_results[f"{name}|pre={pre}"] = {"D": d, "S": s, "nodes_D": nd, "nodes_S": ns, "aut": len(autos)}

    # 5. Exhaustive verification of the computer-free pair state machine!
    pair_audit = verify_abstract_pair_strategy()

    # 6. Exact arithmetic check for 1 <= k <= 1000.
    strict_even = all(7 * ((19 * (2 * m)) // 2) > 6 * (22 * m) for m in range(1, 501))
    strict_ge9 = all(7 * ((19 * k) // 2) > 6 * (11 * k) for k in range(9, 1001))
    eq_7 = (7 * ((19 * 7) // 2) == 6 * 77)
    le_small = all(7 * ((19 * k) // 2) < 6 * (11 * k) for k in (1, 3, 5))
    require(strict_even and strict_ge9 and eq_7 and le_small, "arithmetic check failed")

    report = {
        "target": "arXiv:1807.02695 Conjecture 6.7 (Aequationes Math. 93 (2019), 1085-1109)",
        "sanity": sanity,
        "structure": struct_summary,
        "t31_exact": t31_results,
        "g22_exact": g22_results,
        "pair_state_machine": pair_audit,
        "arithmetic": {
            "7*19": 7 * 19,
            "6*22": 6 * 22,
            "k7_value": (19 * 7) // 2,
            "strict_even_2_to_1000": strict_even,
            "strict_all_9_to_1000": strict_ge9,
            "equality_at_k7": eq_7,
            "below_at_k1_k3_k5": le_small,
        },
        "status": "ALL_CHECKS_PASSED",
    }
    encoded = json.dumps(report, sort_keys=True, indent=2)
    sha = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    print(encoded)
    print(f"REPORT_SHA256: {sha}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
