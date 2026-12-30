module

public import LDomGame.Defs

/-!
# Exact L-Domination Game Value on `X(H)` (Computer-Free Book Proof)

For any finite simple graph `H` on `k >= 1` vertices and any root premark set `A`,
`X H` attaches a private 11-vertex copy of `T(3,1)` at each vertex `r` of `H`,
keeping all edges of `H`:
  - `0`: root `r`
  - `1, 2`: `x1, y1` (`r - x1 - y1`)
  - `3, 4`: `x2, y2` (`r - x2 - y2`)
  - `5, 6`: `x3, y3` (`r - x3 - y3`)
  - `7, 8`: `z, t` (`r - z - t`)
  - `9, 10`: `u, v` (`z - u - v`)

Main theorem:
  `gammaLgPre (X H) (rootPre A) = (19 * k) / 2`
  `gammaLgPre' (X H) (rootPre A) = (19 * k + 1) / 2`.

In particular, `H = K_2` gives a 22-vertex connected tree with `gammaLg = 19 > 132/7 = 6*22/7`,
and `H = P_{2m}` gives an infinite connected-tree family on `22m` vertices with `gammaLg = 19m`.
-/

@[expose] public section

namespace LDomGame

/-- Internal adjacency on the 11-vertex block `T(3,1)`. -/
def adjBlock (a b : Nat) : Bool :=
  (a == 0 && b == 1) || (a == 1 && b == 0) || (a == 1 && b == 2) || (a == 2 && b == 1) ||
  (a == 0 && b == 3) || (a == 3 && b == 0) || (a == 3 && b == 4) || (a == 4 && b == 3) ||
  (a == 0 && b == 5) || (a == 5 && b == 0) || (a == 5 && b == 6) || (a == 6 && b == 5) ||
  (a == 0 && b == 7) || (a == 7 && b == 0) || (a == 7 && b == 8) || (a == 8 && b == 7) ||
  (a == 7 && b == 9) || (a == 9 && b == 7) || (a == 9 && b == 10) || (a == 10 && b == 9)

theorem adjBlock_symm (a b : Fin 11) : adjBlock a.val b.val = adjBlock b.val a.val := by
  revert a b; decide

theorem adjBlock_irrefl (a : Fin 11) : adjBlock a.val a.val = false := by
  revert a; decide

def pack {k : Nat} (c : Fin k) (o : Fin 11) : Fin (k * 11) :=
  ⟨c.val * 11 + o.val, by
    have h1 : (c.val + 1) * 11 ≤ k * 11 := Nat.mul_le_mul_right 11 c.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

theorem pack_div {k : Nat} (c : Fin k) (o : Fin 11) : (pack c o).val / 11 = c.val := by
  unfold pack; dsimp
  rw [Nat.mul_comm c.val 11, Nat.mul_add_div (by omega), Nat.div_eq_of_lt o.isLt, Nat.add_zero]

theorem pack_mod {k : Nat} (c : Fin k) (o : Fin 11) : (pack c o).val % 11 = o.val := by
  unfold pack; dsimp
  rw [Nat.mul_comm c.val 11, Nat.mul_add_mod, Nat.mod_eq_of_lt o.isLt]

theorem div_lt_k {k : Nat} (a : Fin (k * 11)) : a.val / 11 < k :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < 11)).mpr a.isLt

theorem pack_div_mod {k : Nat} (a : Fin (k * 11)) :
    pack ⟨a.val / 11, div_lt_k a⟩ ⟨a.val % 11, Nat.mod_lt _ (by omega)⟩ = a := by
  apply Fin.ext; unfold pack; dsimp; rw [Nat.mul_comm (a.val / 11) 11]; exact Nat.div_add_mod a.val 11

theorem pack_inj {k : Nat} {c1 c2 : Fin k} {o1 o2 : Fin 11}
    (h : pack c1 o1 = pack c2 o2) : c1 = c2 ∧ o1 = o2 := by
  have h1 := congrArg (fun x => x.val / 11) h
  have h2 := congrArg (fun x => x.val % 11) h
  rw [pack_div, pack_div] at h1
  rw [pack_mod, pack_mod] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- The graph `X(H)` on `k * 11` vertices. -/
def XGraph {k : Nat} (H : Graph k) : Graph (k * 11) where
  adj a b :=
    let ca : Fin k := ⟨a.val / 11, div_lt_k a⟩
    let oa := a.val % 11
    let cb : Fin k := ⟨b.val / 11, div_lt_k b⟩
    let ob := b.val % 11
    if ca.val == cb.val then adjBlock oa ob
    else (oa == 0 && ob == 0) && H.adj ca cb
  symm a b := by
    by_cases he : a.val / 11 = b.val / 11
    · simp only [he, beq_self_eq_true, ↓reduceIte]
      exact adjBlock_symm ⟨a.val % 11, Nat.mod_lt _ (by omega)⟩ ⟨b.val % 11, Nat.mod_lt _ (by omega)⟩
    · have h1 : (a.val / 11 == b.val / 11) = false := by cases h : (a.val / 11 == b.val / 11); rfl; exact absurd (beq_iff_eq.mp h) he
      have h2 : (b.val / 11 == a.val / 11) = false := by cases h : (b.val / 11 == a.val / 11); rfl; exact absurd (beq_iff_eq.mp h).symm he
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Bool.and_comm, H.symm]
  loopless a := by
    simp only [beq_self_eq_true, ↓reduceIte]
    exact adjBlock_irrefl ⟨a.val % 11, Nat.mod_lt _ (by omega)⟩

theorem XGraph_adj_same {k : Nat} (H : Graph k) (c : Fin k) (o1 o2 : Fin 11) :
    (XGraph H).adj (pack c o1) (pack c o2) = adjBlock o1.val o2.val := by
  unfold XGraph; dsimp only; simp only [pack_div, pack_mod, beq_self_eq_true, ↓reduceIte]

theorem XGraph_adj_diff {k : Nat} (H : Graph k) {c1 c2 : Fin k} (hne : c1 ≠ c2) (o1 o2 : Fin 11) :
    (XGraph H).adj (pack c1 o1) (pack c2 o2) = ((o1.val == 0 && o2.val == 0) && H.adj c1 c2) := by
  unfold XGraph; dsimp only
  have h1 : (c1.val == c2.val) = false := by
    cases h : (c1.val == c2.val); rfl; exact absurd (Fin.ext (beq_iff_eq.mp h)) hne
  simp only [pack_div, pack_mod, h1, Bool.false_eq_true, ↓reduceIte]

theorem XGraph_isolateFree {k : Nat} (H : Graph k) : IsolateFree (XGraph H) := by
  intro a
  let c : Fin k := ⟨a.val / 11, div_lt_k a⟩
  let o : Fin 11 := ⟨a.val % 11, Nat.mod_lt _ (by omega)⟩
  rw [← pack_div_mod a]
  have hnb : ∀ x : Fin 11, ∃ y : Fin 11, adjBlock x.val y.val = true := by decide
  obtain ⟨y, hy⟩ := hnb o
  exact ⟨pack c y, by rw [XGraph_adj_same]; exact hy⟩

/-- Premark set restricted to roots (`off = 0`). -/
def rootPre {k : Nat} (A : VSet k) : VSet (k * 11) :=
  fun a => (a.val % 11 == 0) && A ⟨a.val / 11, div_lt_k a⟩

/-- Only-roots-marked invariant: holds initially for `rootPre A` (and is preserved by `play` only?
    No, we only need: `∀ c o, o ∈ {1..10} → s.marked (pack c o) = true → ∃ w ∈ copy c, adjBlock w o ∧ s.played w = true`!). -/
def NonRootwf {k : Nat} (H : Graph k) (s : State (k * 11)) : Prop :=
  WellFormed (XGraph H) s ∧
  ∀ (c : Fin k) (o : Fin 11), o.val ≠ 0 →
    s.marked (pack c o) = true →
    ∃ w : Fin 11, adjBlock w.val o.val = true ∧ s.played (pack c w) = true

theorem nonRootwf_init {k : Nat} (H : Graph k) (A : VSet k) :
    NonRootwf H (initState (rootPre A)) := by
  refine ⟨wellFormed_init _ _, fun c o ho hm => ?_⟩
  unfold initState rootPre at hm; dsimp only at hm
  rw [pack_mod] at hm
  have hb : (o.val == 0) = false := by cases h : (o.val == 0); rfl; exact absurd (beq_iff_eq.mp h) ho
  simp [hb] at hm

theorem nonRootwf_play {k : Nat} (H : Graph k) {s : State (k * 11)}
    (h : NonRootwf H s) (a : Fin (k * 11)) :
    NonRootwf H (play (XGraph H) s a) := by
  refine ⟨wellFormed_play h.1 a, fun c o ho hm => ?_⟩
  unfold play at hm
  rcases Bool.or_eq_true _ _ |>.mp hm with hm0 | hadj
  · obtain ⟨w, hw, hp⟩ := h.2 c o ho hm0
    exact ⟨w, hw, play_played_mono _ _ _ _ hp⟩
  · let ca : Fin k := ⟨a.val / 11, div_lt_k a⟩
    let oa : Fin 11 := ⟨a.val % 11, Nat.mod_lt _ (by omega)⟩
    rw [← pack_div_mod a] at hadj ⊢
    by_cases he : ca = c
    · subst he
      rw [XGraph_adj_same] at hadj
      exact ⟨oa, hadj, play_played_self _ _ _⟩
    · rw [XGraph_adj_diff H he] at hadj
      have hb : (o.val == 0) = false := by cases hh : (o.val == 0); rfl; exact absurd (beq_iff_eq.mp hh) ho
      simp [hb] at hadj

/-- Exact leaf-legality lemmas: a non-root leaf `l` with unique neighbor `w` is legal whenever
    `l` is unplayed and `w` is unplayed! (Because `w` is unmarked iff no neighbor of `w` is played.) -/
theorem isLegal_of_unplayed_pair {k : Nat} (H : Graph k) {s : State (k * 11)}
    (h : NonRootwf H s) (c : Fin k) (l w : Fin 11)
    (_hl : l.val ≠ 0) (hw : w.val ≠ 0) (hlp : s.played (pack c l) = false)
    (_hwp : s.played (pack c w) = false) (hadj : adjBlock l.val w.val = true) :
    (∀ u : Fin 11, adjBlock u.val w.val = true → s.played (pack c u) = false) →
    isLegal (XGraph H) s (pack c l) = true := by
  intro hall
  refine (isLegal_iff _ _ _).mpr ⟨hlp, pack c w, ?_, ?_⟩
  · unfold closedNbr; rw [XGraph_adj_same, hadj]; simp
  · cases hm : s.marked (pack c w) with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hup⟩ := h.2 c w hw hm
      rw [hall u hu] at hup; cases hup

-- Clean exact legality: `y_i` is legal iff `y_i` unplayed AND `¬ (r played ∧ x_i played)`.
theorem isLegal_y {k : Nat} (H : Graph k) {s : State (k * 11)} (h : NonRootwf H s)
    (c : Fin k) (i : Fin 3)
    (hyp : s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false)
    (hbl : s.played (pack c 0) = false ∨ s.played (pack c ⟨2 * i.val + 1, by omega⟩) = false) :
    isLegal (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩) = true := by
  let x : Fin 11 := ⟨2 * i.val + 1, by omega⟩
  let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
  have hxy : adjBlock y.val x.val = true := by
    have : ∀ j : Fin 3, adjBlock (2 * j.val + 2) (2 * j.val + 1) = true := by decide
    exact this i
  have hx0 : x.val ≠ 0 := by dsimp [x]; omega
  have hy0 : y.val ≠ 0 := by dsimp [y]; omega
  rcases hbl with hr | hx
  · -- `r` unplayed and `y` unplayed => `x` is unmarked!
    refine (isLegal_iff _ _ _).mpr ⟨hyp, pack c x, ?_, ?_⟩
    · unfold closedNbr; rw [XGraph_adj_same, hxy]; simp
    · cases hm : s.marked (pack c x) with
      | false => rfl
      | true =>
        obtain ⟨u, hu, hup⟩ := h.2 c x hx0 hm
        have hux : u.val = 0 ∨ u.val = 2 * i.val + 2 := by
          have : ∀ (j : Fin 3) (w : Fin 11), adjBlock w.val (2 * j.val + 1) = true →
              w.val = 0 ∨ w.val = 2 * j.val + 2 := by decide
          exact this i u hu
        rcases hux with h0 | h2
        · rw [show u = 0 from Fin.ext h0] at hup; rw [hr] at hup; cases hup
        · rw [show u = y from Fin.ext h2] at hup; rw [hyp] at hup; cases hup
  · -- `x` unplayed => `y` itself is unmarked!
    refine (isLegal_iff _ _ _).mpr ⟨hyp, pack c y, closedNbr_self _ _, ?_⟩
    cases hm : s.marked (pack c y) with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hup⟩ := h.2 c y hy0 hm
      have hux : u.val = 2 * i.val + 1 := by
        have : ∀ (j : Fin 3) (w : Fin 11), adjBlock w.val (2 * j.val + 2) = true →
            w.val = 2 * j.val + 1 := by decide
        exact this i u hu
      rw [show u = x from Fin.ext hux] at hup; rw [hx] at hup; cases hup

theorem isLegal_v {k : Nat} (H : Graph k) {s : State (k * 11)} (h : NonRootwf H s)
    (c : Fin k) (hvp : s.played (pack c 10) = false)
    (hbl : s.played (pack c 7) = false ∨ s.played (pack c 9) = false) :
    isLegal (XGraph H) s (pack c 10) = true := by
  rcases hbl with hz | hu
  · refine (isLegal_iff _ _ _).mpr ⟨hvp, pack c 9, ?_, ?_⟩
    · unfold closedNbr; rw [XGraph_adj_same]
      have : adjBlock (10 : Fin 11).val (9 : Fin 11).val = true := by decide
      rw [this]; simp
    · cases hm : s.marked (pack c 9) with
      | false => rfl
      | true =>
        obtain ⟨w, hw, hwp⟩ := h.2 c 9 (by decide) hm
        have hwu : w.val = 7 ∨ w.val = 10 := by
          have : ∀ x : Fin 11, adjBlock x.val 9 = true → x.val = 7 ∨ x.val = 10 := by decide
          exact this w hw
        rcases hwu with h7 | h10
        · rw [show w = 7 from Fin.ext h7] at hwp; rw [hz] at hwp; cases hwp
        · rw [show w = 10 from Fin.ext h10] at hwp; rw [hvp] at hwp; cases hwp
  · refine (isLegal_iff _ _ _).mpr ⟨hvp, pack c 10, closedNbr_self _ _, ?_⟩
    cases hm : s.marked (pack c 10) with
    | false => rfl
    | true =>
      obtain ⟨w, hw, hwp⟩ := h.2 c 10 (by decide) hm
      have hwu : w.val = 9 := by
        have : ∀ x : Fin 11, adjBlock x.val 10 = true → x.val = 9 := by decide
        exact this w hw
      rw [show w = 9 from Fin.ext hwu] at hwp; rw [hu] at hwp; cases hwp

theorem isLegal_t {k : Nat} (H : Graph k) {s : State (k * 11)} (h : NonRootwf H s)
    (c : Fin k) (htp : s.played (pack c 8) = false)
    (hbl : s.played (pack c 7) = false ∨ (s.played (pack c 0) = false ∧ s.played (pack c 9) = false)) :
    isLegal (XGraph H) s (pack c 8) = true := by
  rcases hbl with hz | ⟨hr, hu⟩
  · refine (isLegal_iff _ _ _).mpr ⟨htp, pack c 8, closedNbr_self _ _, ?_⟩
    cases hm : s.marked (pack c 8) with
    | false => rfl
    | true =>
      obtain ⟨w, hw, hwp⟩ := h.2 c 8 (by decide) hm
      have hw7 : w.val = 7 := by
        have : ∀ x : Fin 11, adjBlock x.val 8 = true → x.val = 7 := by decide
        exact this w hw
      rw [show w = 7 from Fin.ext hw7] at hwp; rw [hz] at hwp; cases hwp
  · refine (isLegal_iff _ _ _).mpr ⟨htp, pack c 7, ?_, ?_⟩
    · unfold closedNbr; rw [XGraph_adj_same]
      have : adjBlock (8 : Fin 11).val (7 : Fin 11).val = true := by decide
      rw [this]; simp
    · cases hm : s.marked (pack c 7) with
      | false => rfl
      | true =>
        obtain ⟨w, hw, hwp⟩ := h.2 c 7 (by decide) hm
        have hw7 : w.val = 0 ∨ w.val = 8 ∨ w.val = 9 := by
          have : ∀ x : Fin 11, adjBlock x.val 7 = true → x.val = 0 ∨ x.val = 8 ∨ x.val = 9 := by decide
          exact this w hw
        rcases hw7 with h0 | h8 | h9
        · rw [show w = 0 from Fin.ext h0] at hwp; rw [hr] at hwp; cases hwp
        · rw [show w = 8 from Fin.ext h8] at hwp; rw [htp] at hwp; cases hwp
        · rw [show w = 9 from Fin.ext h9] at hwp; rw [hu] at hwp; cases hwp

theorem isLegal_support_of_leaf_unplayed {k : Nat} (H : Graph k) {s : State (k * 11)}
    (h : NonRootwf H s) (c : Fin k) (w l : Fin 11)
    (hl : l.val ≠ 0) (hadj : adjBlock w.val l.val = true)
    (huniq : ∀ u : Fin 11, adjBlock u.val l.val = true → u = w)
    (hwp : s.played (pack c w) = false) :
    isLegal (XGraph H) s (pack c w) = true := by
  refine (isLegal_iff _ _ _).mpr ⟨hwp, pack c l, ?_, ?_⟩
  · unfold closedNbr; rw [XGraph_adj_same, hadj]; simp
  · cases hm : s.marked (pack c l) with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hup⟩ := h.2 c l hl hm
      rw [huniq u hu] at hup; rw [hwp] at hup; cases hup

theorem isLegal_root_of_x_unplayed {k : Nat} (H : Graph k) {s : State (k * 11)}
    (h : NonRootwf H s) (c : Fin k) (i : Fin 3)
    (hrp : s.played (pack c 0) = false)
    (hyp : s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false) :
    isLegal (XGraph H) s (pack c 0) = true := by
  let x : Fin 11 := ⟨2 * i.val + 1, by omega⟩
  let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
  have hrx : adjBlock 0 x.val = true := by
    have : ∀ j : Fin 3, adjBlock 0 (2 * j.val + 1) = true := by decide
    exact this i
  refine (isLegal_iff _ _ _).mpr ⟨hrp, pack c x, ?_, ?_⟩
  · unfold closedNbr; rw [XGraph_adj_same]; change (pack c x == pack c 0 || adjBlock 0 x.val) = true; rw [hrx]; simp
  · cases hm : s.marked (pack c x) with
    | false => rfl
    | true =>
      obtain ⟨u, hu, hup⟩ := h.2 c x (by dsimp [x]; omega) hm
      have hux : u.val = 0 ∨ u.val = 2 * i.val + 2 := by
        have : ∀ (j : Fin 3) (w : Fin 11), adjBlock w.val (2 * j.val + 1) = true →
            w.val = 0 ∨ w.val = 2 * j.val + 2 := by decide
        exact this i u hu
      rcases hux with h0 | h2
      · rw [show u = 0 from Fin.ext h0] at hup; rw [hrp] at hup; cases hup
      · rw [show u = y from Fin.ext h2] at hup; rw [hyp] at hup; cases hup

/-! ## Task Counters and Deficit Function per Copy -/

def b2n (b : Bool) : Nat := if b then 1 else 0

def rDone {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat := b2n (s.played (pack c 0))
def tDone {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat := b2n (s.played (pack c 8))
def vDone {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat := b2n (s.played (pack c 10))
def yDone {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat :=
  b2n (s.played (pack c 2)) + b2n (s.played (pack c 4)) + b2n (s.played (pack c 6))
def sDone {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat :=
  b2n (s.played (pack c 1)) + b2n (s.played (pack c 3)) + b2n (s.played (pack c 5)) +
  b2n (s.played (pack c 7)) + b2n (s.played (pack c 9))
def yBlk {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat :=
  b2n (s.played (pack c 0)) + b2n (s.played (pack c 1)) +
  b2n (s.played (pack c 3)) + b2n (s.played (pack c 5))
def vBlk {k : Nat} (s : State (k * 11)) (c : Fin k) : Nat :=
  b2n (s.played (pack c 7)) + b2n (s.played (pack c 9))

inductive CopySt where
  | fresh | normal | waitY | waitV | redY | redV
  deriving DecidableEq

def yNeed : CopySt → Nat
  | .redY => 1
  | _ => 2

def vNeed : CopySt → Nat
  | .redV => 0
  | _ => 1

def yDef {k : Nat} (s : State (k * 11)) (c : Fin k) (yt : Nat) : Nat :=
  if rDone s c = 1 then yt - Nat.min (yDone s c) yt
  else if yDone s c = 3 then 0
  else Nat.max (yt + 1 - yDone s c) 1

def copyDef {k : Nat} (s : State (k * 11)) (c : Fin k) (st : CopySt) : Nat :=
  (5 - sDone s c) + (1 - tDone s c) + (vNeed st - Nat.min (vDone s c) (vNeed st)) +
  yDef s c (yNeed st)

def isCleanSt : CopySt → Bool
  | .fresh | .normal | .waitY | .waitV => true
  | _ => false

def isRedSt : CopySt → Bool
  | .redY | .redV => true
  | _ => false

def isNormalSt : CopySt → Bool
  | .normal => true
  | _ => false

def OkCopy {k : Nat} (s : State (k * 11)) (c : Fin k) : CopySt → Prop
  | .fresh => ∀ o : Fin 11, s.played (pack c o) = false
  | .normal => tDone s c = 1 ∧ (yDone s c < 2 → yBlk s c ≤ yDone s c) ∧ (vDone s c = 0 → vBlk s c = 0)
  | .waitY => tDone s c = 1 ∧ yDone s c = 0 ∧ yBlk s c = 1 ∧ (vDone s c = 0 → vBlk s c = 0)
  | .waitV => tDone s c = 1 ∧ vDone s c = 0 ∧ vBlk s c = 1 ∧ (yDone s c < 2 → yBlk s c ≤ yDone s c)
  | .redY => tDone s c = 1 ∧ (yDone s c = 0 → yBlk s c ≤ 2) ∧ (vDone s c = 0 → vBlk s c = 0)
  | .redV => tDone s c = 1 ∧ (yDone s c < 2 → yBlk s c ≤ yDone s c)

def OkPair {k : Nat} (s : State (k * 11)) (c1 c2 : Fin k) (st1 st2 : CopySt) : Prop :=
  OkCopy s c1 st1 ∧ OkCopy s c2 st2 ∧
  ((isCleanSt st1 = true ∧ isCleanSt st2 = true) ∨
   (isRedSt st1 = true ∧ st2 = .normal) ∨
   (st1 = .normal ∧ isRedSt st2 = true))

def pairBudget {k : Nat} (s : State (k * 11)) (c1 c2 : Fin k) (st1 st2 : CopySt) : Nat :=
  if isCleanSt st1 && isCleanSt st2 then copyDef s c1 st1 + copyDef s c2 st2 - 1
  else copyDef s c1 st1 + copyDef s c2 st2

/-! ## Elementary Counter-Update Lemmas -/

theorem counters_play_diff {k : Nat} (H : Graph k) (s : State (k * 11))
    {c1 c2 : Fin k} (hne : c1 ≠ c2) (o : Fin 11) :
    let s' := play (XGraph H) s (pack c1 o)
    (∀ o2 : Fin 11, s'.played (pack c2 o2) = s.played (pack c2 o2)) := by
  intro s' o2
  apply play_played_other
  intro he; exact hne (pack_inj he).1.symm

theorem okCopy_of_eq {k : Nat} {s1 s2 : State (k * 11)} {c : Fin k} {st : CopySt}
    (heq : ∀ o : Fin 11, s1.played (pack c o) = s2.played (pack c o))
    (h : OkCopy s2 c st) : OkCopy s1 c st := by
  have hr : rDone s1 c = rDone s2 c := by unfold rDone; rw [heq]
  have ht : tDone s1 c = tDone s2 c := by unfold tDone; rw [heq]
  have hv : vDone s1 c = vDone s2 c := by unfold vDone; rw [heq]
  have hy : yDone s1 c = yDone s2 c := by unfold yDone; rw [heq, heq, heq]
  have hyb : yBlk s1 c = yBlk s2 c := by unfold yBlk; rw [heq, heq, heq, heq]
  have hvb : vBlk s1 c = vBlk s2 c := by unfold vBlk; rw [heq, heq]
  cases st <;> dsimp only [OkCopy] at h ⊢
  · intro o; rw [heq]; exact h o
  · rw [ht, hy, hyb, hv, hvb]; exact h
  · rw [ht, hy, hyb, hv, hvb]; exact h
  · rw [ht, hv, hvb, hy, hyb]; exact h
  · rw [ht, hy, hyb, hv, hvb]; exact h
  · rw [ht, hy, hyb]; exact h

theorem copyDef_of_eq {k : Nat} {s1 s2 : State (k * 11)} {c : Fin k} {st : CopySt}
    (heq : ∀ o : Fin 11, s1.played (pack c o) = s2.played (pack c o)) :
    copyDef s1 c st = copyDef s2 c st := by
  unfold copyDef yDef rDone tDone vDone yDone sDone
  rw [heq 0, heq 1, heq 2, heq 3, heq 4, heq 5, heq 6, heq 7, heq 8, heq 9, heq 10]

theorem counters_play_same {k : Nat} (H : Graph k) (s : State (k * 11))
    (c : Fin k) (o : Fin 11) :
    let s' := play (XGraph H) s (pack c o)
    s'.played (pack c o) = true ∧
    (∀ o2 : Fin 11, o2 ≠ o → s'.played (pack c o2) = s.played (pack c o2)) := by
  refine ⟨play_played_self _ _ _, fun o2 ho2 => ?_⟩
  apply play_played_other
  intro he; exact ho2 (pack_inj he).2

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide
theorem yDone_le_3 {k : Nat} (s : State (k * 11)) (c : Fin k) : yDone s c ≤ 3 := by
  unfold yDone b2n; cases s.played (pack c 2) <;> cases s.played (pack c 4) <;> cases s.played (pack c 6) <;> decide
theorem sDone_le_5 {k : Nat} (s : State (k * 11)) (c : Fin k) : sDone s c ≤ 5 := by
  unfold sDone b2n
  cases s.played (pack c 1) <;> cases s.played (pack c 3) <;> cases s.played (pack c 5) <;>
    cases s.played (pack c 7) <;> cases s.played (pack c 9) <;> decide
theorem rDone_le_1 {k : Nat} (s : State (k * 11)) (c : Fin k) : rDone s c ≤ 1 := b2n_le_one _
theorem tDone_le_1 {k : Nat} (s : State (k * 11)) (c : Fin k) : tDone s c ≤ 1 := b2n_le_one _
theorem vDone_le_1 {k : Nat} (s : State (k * 11)) (c : Fin k) : vDone s c ≤ 1 := b2n_le_one _
theorem yBlk_le_4 {k : Nat} (s : State (k * 11)) (c : Fin k) : yBlk s c ≤ 4 := by
  unfold yBlk b2n
  cases s.played (pack c 0) <;> cases s.played (pack c 1) <;>
    cases s.played (pack c 3) <;> cases s.played (pack c 5) <;> decide
theorem vBlk_le_2 {k : Nat} (s : State (k * 11)) (c : Fin k) : vBlk s c ≤ 2 := by
  unfold vBlk b2n; cases s.played (pack c 7) <;> cases s.played (pack c 9) <;> decide

theorem yDone_play_leaf {k : Nat} (H : Graph k) {s : State (k * 11)}
    (c : Fin k) (i : Fin 3) (hyp : s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false) :
    let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
    let s' := play (XGraph H) s (pack c y)
    rDone s' c = rDone s c ∧ tDone s' c = tDone s c ∧ vDone s' c = vDone s c ∧
    sDone s' c = sDone s c ∧ yBlk s' c = yBlk s c ∧ vBlk s' c = vBlk s c ∧
    yDone s' c = yDone s c + 1 := by
  intro y s'
  have ⟨hself, hoth⟩ := counters_play_same H s c y
  have hne : ∀ x : Fin 11, x.val ≠ 2 * i.val + 2 → x ≠ y := fun x hx he => hx (congrArg Fin.val he)
  have e0 := hoth 0 (hne 0 (by omega))
  have e1 := hoth 1 (hne 1 (by omega))
  have e3 := hoth 3 (hne 3 (by omega))
  have e5 := hoth 5 (hne 5 (by omega))
  have e7 := hoth 7 (hne 7 (by omega))
  have e8 := hoth 8 (hne 8 (by omega))
  have e9 := hoth 9 (hne 9 (by omega))
  have e10 := hoth 10 (hne 10 (by omega))
  have hyd : yDone s' c = yDone s c + 1 := by
    rcases i with ⟨iv, hi⟩
    have hi_cases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    unfold yDone b2n
    rcases hi_cases with rfl | rfl | rfl
    · have hy2 : y = 2 := Fin.ext rfl
      have hself' : s'.played (pack c 2) = true := by rw [← hy2]; exact hself
      have hyp' : s.played (pack c 2) = false := by rw [← hy2]; exact hyp
      have e4 := hoth 4 (by rw [hy2]; decide)
      have e6 := hoth 6 (by rw [hy2]; decide)
      rw [hself', hyp', e4, e6]; simp; omega
    · have hy4 : y = 4 := Fin.ext rfl
      have hself' : s'.played (pack c 4) = true := by rw [← hy4]; exact hself
      have hyp' : s.played (pack c 4) = false := by rw [← hy4]; exact hyp
      have e2 := hoth 2 (by rw [hy4]; decide)
      have e6 := hoth 6 (by rw [hy4]; decide)
      rw [hself', hyp', e2, e6]; simp; omega
    · have hy6 : y = 6 := Fin.ext rfl
      have hself' : s'.played (pack c 6) = true := by rw [← hy6]; exact hself
      have hyp' : s.played (pack c 6) = false := by rw [← hy6]; exact hyp
      have e2 := hoth 2 (by rw [hy6]; decide)
      have e4 := hoth 4 (by rw [hy6]; decide)
      rw [hself', hyp', e2, e4]; simp
  exact ⟨by unfold rDone; rw [e0], by unfold tDone; rw [e8], by unfold vDone; rw [e10],
    by unfold sDone; rw [e1, e3, e5, e7, e9], by unfold yBlk; rw [e0, e1, e3, e5],
    by unfold vBlk; rw [e7, e9], hyd⟩

/-- Availability of a legal wanted `y_i` leaf when `yDone < 2` and `yBlk ≤ yDone + 1` (or `yDone = 0 ∧ yBlk ≤ 3`). -/
theorem exists_legal_y {k : Nat} (H : Graph k) {s : State (k * 11)} (hwf : NonRootwf H s)
    (c : Fin k) (hy : (yDone s c < 2 ∧ yBlk s c ≤ yDone s c + 1) ∨ (yDone s c = 0 ∧ yBlk s c ≤ 3)) :
    ∃ i : Fin 3,
      s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false ∧
      isLegal (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩) = true := by
  have hall : ∃ i : Fin 3, s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false ∧
      (s.played (pack c 0) = false ∨ s.played (pack c ⟨2 * i.val + 1, by omega⟩) = false) := by
    unfold yDone yBlk b2n at hy
    cases h0 : s.played (pack c 0) <;> cases h1 : s.played (pack c 1) <;>
    cases h2 : s.played (pack c 2) <;> cases h3 : s.played (pack c 3) <;>
    cases h4 : s.played (pack c 4) <;> cases h5 : s.played (pack c 5) <;>
    cases h6 : s.played (pack c 6)
    all_goals first
      | exact ⟨0, h2, Or.inl h0⟩
      | exact ⟨1, h4, Or.inl h0⟩
      | exact ⟨2, h6, Or.inl h0⟩
      | exact ⟨0, h2, Or.inr h1⟩
      | exact ⟨1, h4, Or.inr h3⟩
      | exact ⟨2, h6, Or.inr h5⟩
      | exact ⟨0, by exact h2, Or.inl (by rfl)⟩
      | exact ⟨1, by exact h4, Or.inl (by rfl)⟩
      | exact ⟨2, by exact h6, Or.inl (by rfl)⟩
      | (simp [h0, h1, h2, h3, h4, h5, h6] at hy)
  obtain ⟨i, hup, hbl⟩ := hall
  exact ⟨i, hup, isLegal_y H hwf c i hup hbl⟩

theorem yDef_step_arith (r r' y y' yt : Nat) (hr : r ≤ r') (hr1 : r' ≤ 1)
    (hy : y ≤ y') (hy1 : y' ≤ y + 1) (hy3 : y' ≤ 3) (hmut : r = r' ∨ y = y') (hyt : yt = 1 ∨ yt = 2) :
    (if r = 1 then yt - Nat.min y yt else if y = 3 then 0 else Nat.max (yt + 1 - y) 1) ≤
    (if r' = 1 then yt - Nat.min y' yt else if y' = 3 then 0 else Nat.max (yt + 1 - y') 1) + 1 := by
  by_cases h1 : r = 1 <;> by_cases h2 : r' = 1 <;>
  by_cases hy0 : y = 3 <;> by_cases hy0' : y' = 3 <;>
  simp only [h1, h2, hy0, hy0', ↓reduceIte, Nat.min_def, Nat.max_def] <;>
  rcases hyt with rfl | rfl <;> rcases hmut with rfl | rfl <;>
  repeat first | exact Nat.zero_le _ | omega | split

/-- Universal single-move drop bound on `copyDef`: playing any unplayed vertex in `c` drops `copyDef` by at most 1. -/
theorem copyDef_play_ge {k : Nat} (H : Graph k) {s : State (k * 11)}
    (c : Fin k) (st : CopySt) (o : Fin 11) (_hp : s.played (pack c o) = false) :
    copyDef s c st ≤ copyDef (play (XGraph H) s (pack c o)) c st + 1 := by
  let s' := play (XGraph H) s (pack c o)
  have ⟨hself, hoth⟩ := counters_play_same H s c o
  have e : ∀ x : Fin 11, s'.played (pack c x) = if o.val = x.val then true else s.played (pack c x) := by
    intro x; by_cases h : o.val = x.val
    · have hx : o = x := Fin.ext h; subst hx; simp [s', hself]
    · simp [s', h, hoth x (fun he => h (congrArg Fin.val he.symm))]
  have hb : ∀ x : Fin 11, b2n (s.played (pack c x)) ≤ b2n (s'.played (pack c x)) := by
    intro x; rw [e x]; by_cases h : o.val = x.val <;> simp [h, b2n]
    cases s.played (pack c x) <;> decide
  have hb_same : ∀ x : Fin 11, o.val ≠ x.val → b2n (s'.played (pack c x)) = b2n (s.played (pack c x)) := by
    intro x hne; rw [e x, ite_eq_right hne]
  have hb_inc_one : ∀ x : Fin 11, b2n (s'.played (pack c x)) ≤ b2n (s.played (pack c x)) + 1 := by
    intro x; have := b2n_le_one (s'.played (pack c x)); omega
  have hr_le : rDone s c ≤ rDone s' c := hb 0
  have ht_le : tDone s c ≤ tDone s' c := hb 8
  have hv_le : vDone s c ≤ vDone s' c := hb 10
  have hy_le : yDone s c ≤ yDone s' c := by unfold yDone; have := hb 2; have := hb 4; have := hb 6; omega
  have hs_le : sDone s c ≤ sDone s' c := by
    unfold sDone; have := hb 1; have := hb 3; have := hb 5; have := hb 7; have := hb 9; omega
  have hsd_max : sDone s' c ≤ sDone s c + 1 := by
    unfold sDone
    by_cases h1 : o.val = 1
    · rw [hb_same 3 (by omega), hb_same 5 (by omega), hb_same 7 (by omega), hb_same 9 (by omega)]; have := hb_inc_one 1; omega
    by_cases h3 : o.val = 3
    · rw [hb_same 1 (by omega), hb_same 5 (by omega), hb_same 7 (by omega), hb_same 9 (by omega)]; have := hb_inc_one 3; omega
    by_cases h5 : o.val = 5
    · rw [hb_same 1 (by omega), hb_same 3 (by omega), hb_same 7 (by omega), hb_same 9 (by omega)]; have := hb_inc_one 5; omega
    by_cases h7 : o.val = 7
    · rw [hb_same 1 (by omega), hb_same 3 (by omega), hb_same 5 (by omega), hb_same 9 (by omega)]; have := hb_inc_one 7; omega
    by_cases h9 : o.val = 9
    · rw [hb_same 1 (by omega), hb_same 3 (by omega), hb_same 5 (by omega), hb_same 7 (by omega)]; have := hb_inc_one 9; omega
    rw [hb_same 1 h1, hb_same 3 h3, hb_same 5 h5, hb_same 7 h7, hb_same 9 h9]; omega
  have hyd_max : yDone s' c ≤ yDone s c + 1 := by
    unfold yDone
    by_cases h2 : o.val = 2
    · rw [hb_same 4 (by omega), hb_same 6 (by omega)]; have := hb_inc_one 2; omega
    by_cases h4 : o.val = 4
    · rw [hb_same 2 (by omega), hb_same 6 (by omega)]; have := hb_inc_one 4; omega
    by_cases h6 : o.val = 6
    · rw [hb_same 2 (by omega), hb_same 4 (by omega)]; have := hb_inc_one 6; omega
    rw [hb_same 2 h2, hb_same 4 h4, hb_same 6 h6]; omega
  have hmut : rDone s c = rDone s' c ∨ yDone s c = yDone s' c := by
    by_cases h0 : o.val = 0
    · right; unfold yDone; rw [hb_same 2 (by omega), hb_same 4 (by omega), hb_same 6 (by omega)]
    · left; unfold rDone; rw [hb_same 0 h0]
  have hy_step := yDef_step_arith (rDone s c) (rDone s' c) (yDone s c) (yDone s' c) (yNeed st)
    hr_le (rDone_le_1 s' c) hy_le hyd_max (yDone_le_3 s' c) hmut (by cases st <;> simp [yNeed])
  have hy_eq_of : rDone s' c = rDone s c → yDone s' c = yDone s c → yDef s' c (yNeed st) = yDef s c (yNeed st) := by
    intro hr hy; unfold yDef; rw [hr, hy]
  have hs_eq_of : o.val ≠ 1 → o.val ≠ 3 → o.val ≠ 5 → o.val ≠ 7 → o.val ≠ 9 → sDone s' c = sDone s c := by
    intro h1 h3 h5 h7 h9; unfold sDone
    rw [hb_same 1 h1, hb_same 3 h3, hb_same 5 h5, hb_same 7 h7, hb_same 9 h9]
  have hy_eq_o : o.val ≠ 2 → o.val ≠ 4 → o.val ≠ 6 → yDone s' c = yDone s c := by
    intro h2 h4 h6; unfold yDone; rw [hb_same 2 h2, hb_same 4 h4, hb_same 6 h6]
  have hvn : vNeed st ≤ 1 := by cases st <;> simp [vNeed]
  have hs5 := sDone_le_5 s' c; have ht1 := tDone_le_1 s' c; have hv1 := vDone_le_1 s' c
  have hmain : copyDef s c st ≤ copyDef s' c st + 1 := by
    by_cases h0 : o.val = 0
    · have hsE := hs_eq_of (by omega) (by omega) (by omega) (by omega) (by omega)
      have htE : tDone s' c = tDone s c := hb_same 8 (by change o.val ≠ 8; omega)
      have hvE : vDone s' c = vDone s c := hb_same 10 (by change o.val ≠ 10; omega)
      have hyE := hy_eq_o (by omega) (by omega) (by omega)
      unfold copyDef; rw [hsE, htE, hvE]
      have : yDef s c (yNeed st) ≤ yDef s' c (yNeed st) + 1 := hy_step
      omega
    by_cases h8 : o.val = 8
    · have hsE := hs_eq_of (by omega) (by omega) (by omega) (by omega) (by omega)
      have hvE : vDone s' c = vDone s c := hb_same 10 (by change o.val ≠ 10; omega)
      have hrE : rDone s' c = rDone s c := hb_same 0 (by change o.val ≠ 0; omega)
      have hyE := hy_eq_o (by omega) (by omega) (by omega)
      unfold copyDef; rw [hsE, hvE, hy_eq_of hrE hyE]; omega
    by_cases h10 : o.val = 10
    · have hsE := hs_eq_of (by omega) (by omega) (by omega) (by omega) (by omega)
      have htE : tDone s' c = tDone s c := hb_same 8 (by change o.val ≠ 8; omega)
      have hrE : rDone s' c = rDone s c := hb_same 0 (by change o.val ≠ 0; omega)
      have hyE := hy_eq_o (by omega) (by omega) (by omega)
      unfold copyDef; rw [hsE, htE, hy_eq_of hrE hyE]
      simp only [Nat.min_def]; split <;> split <;> omega
    by_cases hY : o.val = 2 ∨ o.val = 4 ∨ o.val = 6
    · have hsE := hs_eq_of (by omega) (by omega) (by omega) (by omega) (by omega)
      have htE : tDone s' c = tDone s c := hb_same 8 (by change o.val ≠ 8; omega)
      have hvE : vDone s' c = vDone s c := hb_same 10 (by change o.val ≠ 10; omega)
      unfold copyDef; rw [hsE, htE, hvE]
      have : yDef s c (yNeed st) ≤ yDef s' c (yNeed st) + 1 := hy_step
      omega
    · have htE : tDone s' c = tDone s c := hb_same 8 (by change o.val ≠ 8; omega)
      have hvE : vDone s' c = vDone s c := hb_same 10 (by change o.val ≠ 10; omega)
      have hrE : rDone s' c = rDone s c := hb_same 0 (by change o.val ≠ 0; omega)
      have hyE := hy_eq_o (by omega) (by omega) (by omega)
      unfold copyDef; rw [htE, hvE, hy_eq_of hrE hyE]; omega
  exact hmain

def upgradeSt : CopySt → CopySt
  | .fresh | .waitY | .waitV => .normal
  | x => x

/-- Upgrade/spare move inside a single copy with `copyDef > 0`:
    - `fresh` plays `t` (`8`) -> `normal`
    - `waitY` plays a legal `y_i` -> `normal`
    - `waitV` plays `v` (`10`) -> `normal`
    - `normal`/`redY`/`redV` plays any legal wanted leaf, unplayed support, or `r` -> stays in `st`.
    In every case `copyDef` drops by `1`! -/
theorem exists_upgrade_or_spare {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s) (c : Fin k) (st : CopySt)
    (hok : OkCopy s c st) (hpos : 0 < copyDef s c st) :
    ∃ o : Fin 11,
      isLegal (XGraph H) s (pack c o) = true ∧
      OkCopy (play (XGraph H) s (pack c o)) c (upgradeSt st) ∧
      copyDef (play (XGraph H) s (pack c o)) c (upgradeSt st) + 1 = copyDef s c st := by
  -- Helper: playing `y_i` decreases `yDef` by `1` when `yDone < yt` (or `yDone = 2, rDone = 0`).
  have play_y_step : ∀ (i : Fin 3) (yt : Nat),
      let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
      s.played (pack c y) = false →
      yDone s c < yt → yt ≤ 2 →
      let s' := play (XGraph H) s (pack c y)
      rDone s' c = rDone s c ∧ tDone s' c = tDone s c ∧ vDone s' c = vDone s c ∧
      sDone s' c = sDone s c ∧ yBlk s' c = yBlk s c ∧ vBlk s' c = vBlk s c ∧
      yDone s' c = yDone s c + 1 ∧ yDef s' c yt + 1 = yDef s c yt := by
    intro i yt y hyp hlt hyt2
    obtain ⟨hr, ht, hv, hs, hyb, hvb, hyd⟩ := yDone_play_leaf H c i hyp
    refine ⟨hr, ht, hv, hs, hyb, hvb, hyd, ?_⟩
    unfold yDef; rw [hr, hyd]
    by_cases hr1 : rDone s c = 1
    · rw [ite_eq_left hr1, ite_eq_left hr1]
      simp only [Nat.min_eq_left (by omega : yDone s c + 1 ≤ yt), Nat.min_eq_left (by omega : yDone s c ≤ yt)]; omega
    · rw [ite_eq_right hr1, ite_eq_right hr1, ite_eq_right (by omega : yDone s c ≠ 3), ite_eq_right (by omega : yDone s c + 1 ≠ 3)]
      simp only [Nat.max_def]; split <;> split <;> omega
  have play_v_step :
      s.played (pack c 10) = false →
      let s' := play (XGraph H) s (pack c 10)
      rDone s' c = rDone s c ∧ tDone s' c = tDone s c ∧ vDone s' c = 1 ∧
      yDone s' c = yDone s c ∧ sDone s' c = sDone s c ∧ yBlk s' c = yBlk s c ∧
      vBlk s' c = vBlk s c := by
    intro hvp
    have ⟨hself, hoth⟩ := counters_play_same H s c 10
    refine ⟨by unfold rDone; rw [hoth 0 (by decide)],
      by unfold tDone; rw [hoth 8 (by decide)],
      by unfold vDone; rw [hself]; rfl,
      by unfold yDone; rw [hoth 2 (by decide), hoth 4 (by decide), hoth 6 (by decide)],
      by unfold sDone; rw [hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)],
      by unfold yBlk; rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)],
      by unfold vBlk; rw [hoth 7 (by decide), hoth 9 (by decide)]⟩
  -- Helper for finished-task spare move (`yDone ≥ yNeed st ∧ vDone ≥ vNeed st`).
  have spare_done : ∀ (st0 : CopySt),
      OkCopy s c st0 → yNeed st0 ≤ yDone s c → vNeed st0 ≤ vDone s c →
      tDone s c = 1 → 0 < copyDef s c st0 →
      ∃ o : Fin 11,
        isLegal (XGraph H) s (pack c o) = true ∧
        OkCopy (play (XGraph H) s (pack c o)) c st0 ∧
        copyDef (play (XGraph H) s (pack c o)) c st0 + 1 = copyDef s c st0 := by
    intro st0 hok0 hyn hvn ht1 hpos0
    by_cases hs : sDone s c < 5
    · -- Some support in `{1, 3, 5, 7, 9}` is unplayed; its private leaf guarantees legality!
      have hex_sup : ∃ (w l : Fin 11), (w = 1 ∨ w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9) ∧
          l.val ≠ 0 ∧ adjBlock w.val l.val = true ∧
          (∀ u : Fin 11, adjBlock u.val l.val = true → u = w) ∧
          s.played (pack c w) = false := by
        unfold sDone b2n at hs
        cases h1 : s.played (pack c 1)
        · exact ⟨1, 2, Or.inl rfl, by decide, by decide, fun u hu => by revert u hu; decide, h1⟩
        cases h3 : s.played (pack c 3)
        · exact ⟨3, 4, Or.inr (Or.inl rfl), by decide, by decide, fun u hu => by revert u hu; decide, h3⟩
        cases h5 : s.played (pack c 5)
        · exact ⟨5, 6, Or.inr (Or.inr (Or.inl rfl)), by decide, by decide, fun u hu => by revert u hu; decide, h5⟩
        cases h7 : s.played (pack c 7)
        · exact ⟨7, 8, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, by decide, fun u hu => by revert u hu; decide, h7⟩
        cases h9 : s.played (pack c 9)
        · exact ⟨9, 10, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by decide, by decide, fun u hu => by revert u hu; decide, h9⟩
        simp [h1, h3, h5, h7, h9] at hs
      obtain ⟨w, l, hw_mem, hl0, hwl, huniq, hwp⟩ := hex_sup
      have ⟨hself, hoth⟩ := counters_play_same H s c w
      have hr_eq : rDone (play (XGraph H) s (pack c w)) c = rDone s c := by
        unfold rDone; rw [hoth 0 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide)]
      have ht_eq : tDone (play (XGraph H) s (pack c w)) c = 1 := by
        unfold tDone; rw [hoth 8 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide)]; exact ht1
      have hv_eq : vDone (play (XGraph H) s (pack c w)) c = vDone s c := by
        unfold vDone; rw [hoth 10 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide)]
      have hy_eq : yDone (play (XGraph H) s (pack c w)) c = yDone s c := by
        unfold yDone
        rw [hoth 2 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide),
            hoth 4 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide),
            hoth 6 (by rcases hw_mem with rfl|rfl|rfl|rfl|rfl <;> decide)]
      have hs_eq : sDone (play (XGraph H) s (pack c w)) c = sDone s c + 1 := by
        unfold sDone b2n
        rcases hw_mem with rfl | rfl | rfl | rfl | rfl
        · rw [hself, hwp, hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
        · rw [hself, hwp, hoth 1 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
        · rw [hself, hwp, hoth 1 (by decide), hoth 3 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
        · rw [hself, hwp, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 9 (by decide)]; simp; omega
        · rw [hself, hwp, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide)]; simp
      refine ⟨w, isLegal_support_of_leaf_unplayed H hwf c w l hl0 hwl huniq hwp, ?_, ?_⟩
      · cases st0 <;> dsimp only [OkCopy, yNeed, vNeed] at hok0 hyn hvn ⊢
        · exact absurd ht1 (by
            have : tDone s c = 0 := by unfold tDone; rw [hok0 8]; rfl
            omega)
        · exact ⟨ht_eq, by rw [hy_eq]; omega, by rw [hv_eq]; omega⟩
        · exact absurd hyn (by omega)
        · exact absurd hvn (by omega)
        · exact ⟨ht_eq, by rw [hy_eq]; omega, by rw [hv_eq]; omega⟩
        · exact ⟨ht_eq, by rw [hy_eq]; omega⟩
      · have hs5 : sDone s c < 5 := hs
        have hydef_eq : yDef (play (XGraph H) s (pack c w)) c (yNeed st0) = yDef s c (yNeed st0) := by
          unfold yDef; rw [hr_eq, hy_eq]
        unfold copyDef; rw [ht_eq, hv_eq, hs_eq, ht1, hydef_eq]; omega
    · have hydef : yDef s c (yNeed st0) > 0 := by
        have hv0 : vNeed st0 - Nat.min (vDone s c) (vNeed st0) = 0 := by
          simp only [Nat.min_def]; split <;> omega
        have hs5 : sDone s c = 5 := by have := sDone_le_5 s c; omega
        unfold copyDef at hpos0; rw [hs5, ht1, hv0] at hpos0; omega
      have hrc : rDone s c = 0 ∧ yDone s c < 3 := by
        unfold yDef at hydef
        by_cases hr1 : rDone s c = 1
        · rw [ite_eq_left hr1] at hydef; simp only [Nat.min_def] at hydef; split at hydef <;> omega
        · have hr0 : rDone s c = 0 := by have := rDone_le_1 s c; omega
          rw [ite_eq_right hr1] at hydef
          by_cases h3 : yDone s c = 3
          · rw [ite_eq_left h3] at hydef; omega
          · have := yDone_le_3 s c; exact ⟨hr0, by omega⟩
      have hrp : s.played (pack c 0) = false := by
        unfold rDone b2n at hrc; cases h0 : s.played (pack c 0) <;> simp [h0] at hrc; rfl
      have hex_y : ∃ i : Fin 3, s.played (pack c ⟨2 * i.val + 2, by omega⟩) = false := by
        unfold yDone b2n at hrc
        cases h2 : s.played (pack c 2); exact ⟨0, h2⟩
        cases h4 : s.played (pack c 4); exact ⟨1, h4⟩
        cases h6 : s.played (pack c 6); exact ⟨2, h6⟩
        simp [h2, h4, h6] at hrc
      obtain ⟨i, hyp⟩ := hex_y
      have ⟨hself, hoth⟩ := counters_play_same H s c 0
      have ht_eq : tDone (play (XGraph H) s (pack c 0)) c = 1 := by
        unfold tDone; rw [hoth 8 (by decide)]; exact ht1
      have hv_eq : vDone (play (XGraph H) s (pack c 0)) c = vDone s c := by
        unfold vDone; rw [hoth 10 (by decide)]
      have hy_eq : yDone (play (XGraph H) s (pack c 0)) c = yDone s c := by
        unfold yDone; rw [hoth 2 (by decide), hoth 4 (by decide), hoth 6 (by decide)]
      have hs_eq : sDone (play (XGraph H) s (pack c 0)) c = sDone s c := by
        unfold sDone; rw [hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]
      have hr_eq : rDone (play (XGraph H) s (pack c 0)) c = 1 := by
        unfold rDone; rw [hself]; rfl
      refine ⟨0, isLegal_root_of_x_unplayed H hwf c i hrp hyp, ?_, ?_⟩
      · cases st0 <;> dsimp only [OkCopy, yNeed, vNeed] at hok0 hyn hvn ⊢
        · exact absurd ht1 (by
            have h0t : tDone s c = 0 := by unfold tDone; rw [hok0 8]; rfl
            omega)
        · exact ⟨ht_eq, by rw [hy_eq]; omega, by rw [hv_eq]; omega⟩
        · exact absurd hyn (by omega)
        · exact absurd hvn (by omega)
        · exact ⟨ht_eq, by rw [hy_eq]; omega, by rw [hv_eq]; omega⟩
        · exact ⟨ht_eq, by rw [hy_eq]; omega⟩
      · have hr_eq : rDone (play (XGraph H) s (pack c 0)) c = 1 := by
          unfold rDone; rw [hself]; rfl
        have hyn' : yNeed st0 ≤ yDone s c := hyn
        have h3 : yDone s c ≠ 3 := by omega
        have hydef_eq : yDef (play (XGraph H) s (pack c 0)) c (yNeed st0) = 0 := by
          unfold yDef; rw [hr_eq, hy_eq, ite_eq_left rfl]; simp only [Nat.min_def]; split <;> omega
        have hydef_s : yDef s c (yNeed st0) = 1 := by
          unfold yDef; rw [hrc.1, ite_eq_right (by omega), ite_eq_right h3]
          simp only [Nat.max_def]; split <;> omega
        unfold copyDef; rw [ht_eq, hv_eq, hs_eq, ht1, hydef_eq, hydef_s]
  cases st with
  | fresh =>
    have h0 := hok
    have ⟨hself, hoth⟩ := counters_play_same H s c 8
    refine ⟨8, isLegal_t H hwf c (h0 8) (Or.inl (h0 7)), ?_, ?_⟩
    · refine ⟨by unfold tDone; rw [hself]; rfl, ?_, ?_⟩
      · intro _; unfold yBlk; rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), h0 0, h0 1, h0 3, h0 5]; simp [b2n]
      · intro _; unfold vBlk; rw [hoth 7 (by decide), hoth 9 (by decide), h0 7, h0 9]; simp [b2n]
    · change copyDef (play (XGraph H) s (pack c 8)) c .normal + 1 = copyDef s c .fresh
      unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
      rw [hself, hoth 0 (by decide), hoth 1 (by decide), hoth 2 (by decide), hoth 3 (by decide),
          hoth 4 (by decide), hoth 5 (by decide), hoth 6 (by decide), hoth 7 (by decide),
          hoth 9 (by decide), hoth 10 (by decide)]
      rw [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10]; decide
  | waitY =>
    obtain ⟨ht1, hy0, hyb1, hvc⟩ := hok
    obtain ⟨i, hyp, hleg⟩ := exists_legal_y H hwf c (Or.inl ⟨by omega, by omega⟩)
    obtain ⟨hr, ht, hv, hs, hyb, hvb, hy, hydef⟩ := play_y_step i 2 hyp (by omega) (by omega)
    refine ⟨⟨2 * i.val + 2, by omega⟩, hleg, ⟨by omega, fun _ => by omega, fun h => by rw [hvb]; exact hvc (by omega)⟩, ?_⟩
    change copyDef (play (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩)) c .normal + 1 = copyDef s c .waitY
    unfold copyDef; simp only [yNeed, vNeed]; rw [hs, ht, hv]
    exact by omega
  | waitV =>
    obtain ⟨ht1, hv0, hvb1, hyc⟩ := hok
    have hvp : s.played (pack c 10) = false := by unfold vDone b2n at hv0; cases h : s.played (pack c 10) <;> simp [h] at hv0; rfl
    obtain ⟨hr, ht, hv, hy, hs, hyb, hvb⟩ := play_v_step hvp
    have hbl_v : s.played (pack c 7) = false ∨ s.played (pack c 9) = false := by
      unfold vBlk b2n at hvb1
      cases h7 : s.played (pack c 7) <;> cases h9 : s.played (pack c 9) <;> simp [h7, h9] at hvb1
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨10, isLegal_v H hwf c hvp hbl_v,
      ⟨by rw [ht]; exact ht1, fun h => by rw [hyb, hy]; rw [hy] at h; exact hyc h, fun h => by omega⟩, ?_⟩
    change copyDef (play (XGraph H) s (pack c 10)) c .normal + 1 = copyDef s c .waitV
    unfold copyDef; simp only [yNeed, vNeed]
    have hyd_eq : yDef (play (XGraph H) s (pack c 10)) c 2 = yDef s c 2 := by unfold yDef; rw [hr, hy]
    rw [ht, hv, hs, hv0, hyd_eq]; simp only [Nat.min_def]; split <;> split <;> omega
  | normal =>
    obtain ⟨ht1, hyc, hvc⟩ := hok
    by_cases hyl : yDone s c < 2
    · obtain ⟨i, hyp, hleg⟩ := exists_legal_y H hwf c (Or.inl ⟨hyl, by have := hyc hyl; omega⟩)
      obtain ⟨hr, ht, hv, hs, hyb, hvb, hy, hydef⟩ := play_y_step i 2 hyp hyl (by omega)
      refine ⟨⟨2 * i.val + 2, by omega⟩, hleg, ⟨by rw [ht]; exact ht1, fun _ => by have := hyc hyl; omega, fun h => by rw [hvb]; exact hvc (by rw [← hv]; exact h)⟩, ?_⟩
      change copyDef (play (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩)) c .normal + 1 = copyDef s c .normal
      unfold copyDef; simp only [yNeed, vNeed]; rw [hs, ht, hv]; exact by omega
    · by_cases hvl : vDone s c < 1
      · have hv0 : vDone s c = 0 := by omega
        have hvp : s.played (pack c 10) = false := by unfold vDone b2n at hv0; cases h : s.played (pack c 10) <;> simp [h] at hv0; rfl
        have hvb0 := hvc hv0
        obtain ⟨hr, ht, hv, hy, hs, hyb, hvb⟩ := play_v_step hvp
        refine ⟨10, isLegal_v H hwf c hvp (Or.inl (by unfold vBlk b2n at hvb0; cases h7 : s.played (pack c 7) <;> simp [h7] at hvb0; rfl)),
          ⟨by rw [ht]; exact ht1, fun h => by rw [hyb, hy]; rw [hy] at h; exact hyc h, fun h => by omega⟩, ?_⟩
        change copyDef (play (XGraph H) s (pack c 10)) c .normal + 1 = copyDef s c .normal
        unfold copyDef; simp only [yNeed, vNeed]
        have hyd_eq : yDef (play (XGraph H) s (pack c 10)) c 2 = yDef s c 2 := by unfold yDef; rw [hr, hy]
        rw [ht, hv, hs, hv0, hyd_eq]; simp only [Nat.min_def]; split <;> split <;> omega
      · exact spare_done .normal ⟨ht1, hyc, hvc⟩ (by simp [yNeed]; omega) (by simp [vNeed]; omega) ht1 hpos
  | redY =>
    obtain ⟨ht1, hyc, hvc⟩ := hok
    by_cases hyl : yDone s c < 1
    · have hy0 : yDone s c = 0 := by omega
      obtain ⟨i, hyp, hleg⟩ := exists_legal_y H hwf c (Or.inr ⟨hy0, by have := hyc hy0; omega⟩)
      obtain ⟨hr, ht, hv, hs, hyb, hvb, hy, hydef⟩ := play_y_step i 1 hyp hyl (by omega)
      refine ⟨⟨2 * i.val + 2, by omega⟩, hleg, ⟨by rw [ht]; exact ht1, fun h => by omega, fun h => by rw [hvb]; exact hvc (by rw [← hv]; exact h)⟩, ?_⟩
      change copyDef (play (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩)) c .redY + 1 = copyDef s c .redY
      unfold copyDef; simp only [yNeed, vNeed]; rw [hs, ht, hv]; exact by omega
    · by_cases hvl : vDone s c < 1
      · have hv0 : vDone s c = 0 := by omega
        have hvp : s.played (pack c 10) = false := by unfold vDone b2n at hv0; cases h : s.played (pack c 10) <;> simp [h] at hv0; rfl
        have hvb0 := hvc hv0
        obtain ⟨hr, ht, hv, hy, hs, hyb, hvb⟩ := play_v_step hvp
        refine ⟨10, isLegal_v H hwf c hvp (Or.inl (by unfold vBlk b2n at hvb0; cases h7 : s.played (pack c 7) <;> simp [h7] at hvb0; rfl)),
          ⟨by rw [ht]; exact ht1, fun h => by rw [hyb]; rw [hy] at h; exact hyc (by omega), fun h => by omega⟩, ?_⟩
        change copyDef (play (XGraph H) s (pack c 10)) c .redY + 1 = copyDef s c .redY
        unfold copyDef; simp only [yNeed, vNeed]
        have hyd_eq : yDef (play (XGraph H) s (pack c 10)) c 1 = yDef s c 1 := by unfold yDef; rw [hr, hy]
        rw [ht, hv, hs, hv0, hyd_eq]; simp only [Nat.min_def]; split <;> split <;> omega
      · exact spare_done .redY ⟨ht1, hyc, hvc⟩ (by simp [yNeed]; omega) (by simp [vNeed]; omega) ht1 hpos
  | redV =>
    obtain ⟨ht1, hyc⟩ := hok
    by_cases hyl : yDone s c < 2
    · obtain ⟨i, hyp, hleg⟩ := exists_legal_y H hwf c (Or.inl ⟨hyl, by have := hyc hyl; omega⟩)
      obtain ⟨hr, ht, hv, hs, hyb, hvb, hy, hydef⟩ := play_y_step i 2 hyp hyl (by omega)
      refine ⟨⟨2 * i.val + 2, by omega⟩, hleg, ⟨by rw [ht]; exact ht1, fun _ => by have := hyc hyl; omega⟩, ?_⟩
      change copyDef (play (XGraph H) s (pack c ⟨2 * i.val + 2, by omega⟩)) c .redV + 1 = copyDef s c .redV
      unfold copyDef; simp only [yNeed, vNeed]; rw [hs, ht, hv]; exact by omega
    · exact spare_done .redV ⟨ht1, hyc⟩ (by simp [yNeed]; omega) (by simp [vNeed]) ht1 hpos

/-! ## Pair-Level Strategy (`19` moves per pair, `9`/`10` for singleton) -/

def singletonSub1 : CopySt → Bool
  | .fresh | .waitY | .waitV => true
  | .normal | .redY | .redV => false

/-- A slot list partitions copies into disjoint pairs plus an optional singleton. -/
def slotBudget {k : Nat} (s : State (k * 11)) : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) → Nat
  | Sum.inl (c, st) => copyDef s c st - if singletonSub1 st then 1 else 0
  | Sum.inr (c1, c2, st1, st2) => pairBudget s c1 c2 st1 st2

def slotOk {k : Nat} (s : State (k * 11)) : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) → Prop
  | Sum.inl (c, st) => OkCopy s c st
  | Sum.inr (c1, c2, st1, st2) => OkPair s c1 c2 st1 st2

def totalBudget {k : Nat} (s : State (k * 11)) (slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))) : Nat :=
  (slots.map (slotBudget s)).sum

def slotCopies {k : Nat} : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) → List (Fin k)
  | Sum.inl (c, _) => [c]
  | Sum.inr (c1, c2, _, _) => [c1, c2]

theorem exists_move_from_slots {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s)
    (slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)))
    (hdj : (slots.flatMap slotCopies).Nodup)
    (hok : ∀ sl ∈ slots, slotOk s sl)
    (hpos : 0 < totalBudget s slots) :
    ∃ (u : Fin (k * 11)) (slots' : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))),
      isLegal (XGraph H) s u = true ∧
      ⟨u.val / 11, div_lt_k u⟩ ∈ slots.flatMap slotCopies ∧
      slots'.flatMap slotCopies = slots.flatMap slotCopies ∧
      (∀ sl ∈ slots', slotOk (play (XGraph H) s u) sl) ∧
      totalBudget s slots ≤ totalBudget (play (XGraph H) s u) slots' + 1 := by
  induction slots with
  | nil => simp [totalBudget] at hpos
  | cons sl rest ih =>
    simp only [totalBudget, List.map_cons, List.sum_cons] at hpos
    simp only [List.flatMap_cons] at hdj
    have ⟨hdj_l, hdj_r, hdj_x⟩ := List.nodup_append.mp hdj
    have hok_sl := hok sl List.mem_cons_self
    have hok_r : ∀ x ∈ rest, slotOk s x := fun x hx => hok x (List.mem_cons_of_mem sl hx)
    by_cases hsl : 0 < slotBudget s sl
    · have hupd_rest : ∀ (c : Fin k) (hc : c ∈ slotCopies sl) (o : Fin 11),
          ∀ x ∈ rest, slotOk (play (XGraph H) s (pack c o)) x ∧
            slotBudget (play (XGraph H) s (pack c o)) x = slotBudget s x := by
        intro c hc o x hx
        have hne : ∀ c' ∈ slotCopies x, c ≠ c' := fun c' hc' =>
          hdj_x c hc c' (List.mem_flatMap.mpr ⟨x, hx, hc'⟩)
        cases x with
        | inl p =>
          have heq := counters_play_diff H s (hne p.1 List.mem_cons_self) o
          exact ⟨okCopy_of_eq heq (hok_r _ hx), by dsimp only [slotBudget]; rw [copyDef_of_eq heq]⟩
        | inr p =>
          have heq1 := counters_play_diff H s (hne p.1 List.mem_cons_self) o
          have heq2 := counters_play_diff H s (hne p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)) o
          exact ⟨⟨okCopy_of_eq heq1 (hok_r _ hx).1, okCopy_of_eq heq2 (hok_r _ hx).2.1, (hok_r _ hx).2.2⟩,
            by dsimp only [slotBudget, pairBudget]; rw [copyDef_of_eq heq1, copyDef_of_eq heq2]⟩
      cases sl with
      | inl p =>
        obtain ⟨c, st⟩ := p
        obtain ⟨o, hleg, hok', hdec⟩ := exists_upgrade_or_spare H hwf c st hok_sl (by dsimp only [slotBudget] at hsl; omega)
        let sl' : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) := Sum.inl (c, upgradeSt st)
        refine ⟨pack c o, sl' :: rest, hleg, ?_, rfl, ?_, ?_⟩
        · have hd : (⟨(pack c o).val / 11, div_lt_k (pack c o)⟩ : Fin k) = c := Fin.ext (pack_div c o)
          rw [hd]; simp [slotCopies]
        · intro x hx; cases List.mem_cons.mp hx with
          | inl h => subst h; exact hok'
          | inr h => exact (hupd_rest c List.mem_cons_self o x h).1
        · unfold totalBudget; simp only [List.map_cons, List.sum_cons]
          have hsum_r : (rest.map (slotBudget (play (XGraph H) s (pack c o)))).sum = (rest.map (slotBudget s)).sum := by
            congr 1; apply List.map_congr_left; intro x hx; exact (hupd_rest c List.mem_cons_self o x hx).2
          rw [hsum_r]; dsimp only [slotBudget, sl'] at hsl ⊢
          have hdec' : copyDef (play (XGraph H) s (pack c o)) c (upgradeSt st) + 1 = copyDef s c st := hdec
          cases st <;> dsimp only [upgradeSt, singletonSub1] at hsl hdec' ⊢ <;> simp at hsl hdec' ⊢ <;> omega
      | inr p =>
        obtain ⟨c1, c2, st1, st2⟩ := p
        have hne12 : c1 ≠ c2 := fun h => by
          subst h; exact (List.nodup_cons.mp hdj_l).1 List.mem_cons_self
        by_cases hc1 : 0 < copyDef s c1 st1
        · obtain ⟨o, hleg, hok1', hdec⟩ := exists_upgrade_or_spare H hwf c1 st1 hok_sl.1 hc1
          have heq2 := counters_play_diff H s hne12 o
          let sl' : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) := Sum.inr (c1, c2, upgradeSt st1, st2)
          refine ⟨pack c1 o, sl' :: rest, hleg, ?_, rfl, ?_, ?_⟩
          · have hd : (⟨(pack c1 o).val / 11, div_lt_k (pack c1 o)⟩ : Fin k) = c1 := Fin.ext (pack_div c1 o)
            rw [hd]; simp [slotCopies]
          · intro x hx; cases List.mem_cons.mp hx with
            | inl h =>
              subst h; refine ⟨hok1', okCopy_of_eq heq2 hok_sl.2.1, ?_⟩
              rcases hok_sl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by cases st1 <;> simp [upgradeSt, isCleanSt] at h1 ⊢, h2⟩
              · right; left; exact ⟨by cases st1 <;> simp [upgradeSt, isRedSt] at h1 ⊢, h2⟩
              · right; right; exact ⟨by subst h1; rfl, h2⟩
            | inr h => exact (hupd_rest c1 List.mem_cons_self o x h).1
          · unfold totalBudget; simp only [List.map_cons, List.sum_cons]
            have hsum_r : (rest.map (slotBudget (play (XGraph H) s (pack c1 o)))).sum = (rest.map (slotBudget s)).sum := by
              congr 1; apply List.map_congr_left; intro x hx; exact (hupd_rest c1 List.mem_cons_self o x hx).2
            rw [hsum_r]; dsimp only [slotBudget, pairBudget, sl'] at hsl ⊢
            rw [copyDef_of_eq heq2]
            have hdec' : copyDef (play (XGraph H) s (pack c1 o)) c1 (upgradeSt st1) + 1 = copyDef s c1 st1 := hdec
            cases st1 <;> cases st2 <;> dsimp only [upgradeSt, isCleanSt] at hsl hdec' ⊢ <;> simp at hsl hdec' ⊢ <;> omega
        · have hc2 : 0 < copyDef s c2 st2 := by
            dsimp only [slotBudget, pairBudget] at hsl
            cases st1 <;> cases st2 <;> simp [isCleanSt] at hsl ⊢ <;> omega
          obtain ⟨o, hleg, hok2', hdec⟩ := exists_upgrade_or_spare H hwf c2 st2 hok_sl.2.1 hc2
          have heq1 := counters_play_diff H s (Ne.symm hne12) o
          let sl' : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt) := Sum.inr (c1, c2, st1, upgradeSt st2)
          refine ⟨pack c2 o, sl' :: rest, hleg, ?_, rfl, ?_, ?_⟩
          · have hd : (⟨(pack c2 o).val / 11, div_lt_k (pack c2 o)⟩ : Fin k) = c2 := Fin.ext (pack_div c2 o)
            rw [hd]; simp [slotCopies]
          · intro x hx; cases List.mem_cons.mp hx with
            | inl h =>
              subst h; refine ⟨okCopy_of_eq heq1 hok_sl.1, hok2', ?_⟩
              rcases hok_sl.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨h1, by cases st2 <;> simp [upgradeSt, isCleanSt] at h2 ⊢⟩
              · right; left; exact ⟨h1, by subst h2; rfl⟩
              · right; right; exact ⟨h1, by cases st2 <;> simp [upgradeSt, isRedSt] at h2 ⊢⟩
            | inr h => exact (hupd_rest c2 (List.mem_cons_of_mem _ List.mem_cons_self) o x h).1
          · unfold totalBudget; simp only [List.map_cons, List.sum_cons]
            have hsum_r : (rest.map (slotBudget (play (XGraph H) s (pack c2 o)))).sum = (rest.map (slotBudget s)).sum := by
              congr 1; apply List.map_congr_left; intro x hx; exact (hupd_rest c2 (List.mem_cons_of_mem _ List.mem_cons_self) o x hx).2
            rw [hsum_r]; dsimp only [slotBudget, pairBudget, sl'] at hsl ⊢
            rw [copyDef_of_eq heq1]
            have hdec' : copyDef (play (XGraph H) s (pack c2 o)) c2 (upgradeSt st2) + 1 = copyDef s c2 st2 := hdec
            cases st1 <;> cases st2 <;> dsimp only [upgradeSt, isCleanSt] at hsl hdec' ⊢ <;> simp at hsl hdec' ⊢ <;> omega
    · obtain ⟨u, rest', hleg, hu_mem, hflat, hok', hbud⟩ := ih hdj_r hok_r (by
        have hsl0 : slotBudget s sl = 0 := Nat.eq_zero_of_not_pos hsl
        unfold totalBudget; rw [hsl0, Nat.zero_add] at hpos; exact hpos)
      have hne_u : ∀ c ∈ slotCopies sl, c ≠ ⟨u.val / 11, div_lt_k u⟩ :=
        fun c hc he => hdj_x c hc _ (he ▸ hu_mem) rfl
      refine ⟨u, sl :: rest', hleg, List.mem_append_right _ hu_mem, by simp [hflat], ?_, ?_⟩
      · intro x hx; cases List.mem_cons.mp hx with
        | inl h =>
          subst h; cases x with
          | inl p =>
            have heq := counters_play_diff H s (Ne.symm (hne_u p.1 List.mem_cons_self)) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            rw [← pack_div_mod u]; exact okCopy_of_eq heq hok_sl
          | inr p =>
            have heq1 := counters_play_diff H s (Ne.symm (hne_u p.1 List.mem_cons_self)) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            have heq2 := counters_play_diff H s (Ne.symm (hne_u p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self))) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            rw [← pack_div_mod u]; exact ⟨okCopy_of_eq heq1 hok_sl.1, okCopy_of_eq heq2 hok_sl.2.1, hok_sl.2.2⟩
        | inr h => exact hok' x h
      · unfold totalBudget; simp only [List.map_cons, List.sum_cons]
        have hkeep : slotBudget (play (XGraph H) s u) sl = slotBudget s sl := by
          cases sl with
          | inl p =>
            have heq := counters_play_diff H s (Ne.symm (hne_u p.1 List.mem_cons_self)) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            rw [← pack_div_mod u]; dsimp only [slotBudget]; rw [copyDef_of_eq heq]
          | inr p =>
            have heq1 := counters_play_diff H s (Ne.symm (hne_u p.1 List.mem_cons_self)) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            have heq2 := counters_play_diff H s (Ne.symm (hne_u p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self))) ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
            rw [← pack_div_mod u]; dsimp only [slotBudget, pairBudget]; rw [copyDef_of_eq heq1, copyDef_of_eq heq2]
        rw [hkeep]; unfold totalBudget at hbud; omega

/-! ## Dominator Move Handling Inside a Copy / Slot -/

theorem copyDef_pos_of_clean_nonnormal {k : Nat} {s : State (k * 11)} {c : Fin k} {st : CopySt}
    (hok : OkCopy s c st) (h : st = .fresh ∨ st = .waitY ∨ st = .waitV) :
    0 < copyDef s c st := by
  rcases h with rfl | rfl | rfl
  · have h0' : ∀ x : Fin 11, s.played (pack c x) = false := hok
    unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
    rw [h0' 0, h0' 1, h0' 2, h0' 3, h0' 4, h0' 5, h0' 6, h0' 7, h0' 8, h0' 9, h0' 10]; decide
  · obtain ⟨_, hy0, _, _⟩ := hok
    unfold copyDef yDef yNeed vNeed; rw [hy0]
    by_cases hr : rDone s c = 1 <;> simp [hr]
  · obtain ⟨_, hv0, _, _⟩ := hok
    unfold copyDef yNeed vNeed; rw [hv0]; simp only [Nat.min_def]; split <;> omega

theorem normal_like_dom_move {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s) (c : Fin k) (st : CopySt)
    (hst : st = .normal ∨ st = .redY ∨ st = .redV)
    (hok : OkCopy s c st) (o : Fin 11) (hp : s.played (pack c o) = false) :
    let s1 := play (XGraph H) s (pack c o)
    (OkCopy s1 c st ∧ copyDef s c st ≤ copyDef s1 c st + 1) ∨
    (∃ r : Fin 11, isLegal (XGraph H) s1 (pack c r) = true ∧
      OkCopy (play (XGraph H) s1 (pack c r)) c st ∧
      copyDef s c st ≤ copyDef (play (XGraph H) s1 (pack c r)) c st + 2) := by
  intro s1
  have hdef1 : copyDef s c st ≤ copyDef s1 c st + 1 := copyDef_play_ge H c st o hp
  have ⟨hself, hoth⟩ := counters_play_same H s c o
  have ht_eq : ∀ ht1 : tDone s c = 1, tDone s1 c = 1 := by
    intro ht1
    have ho8 : o ≠ 8 := by intro he; subst he; unfold tDone b2n at ht1; simp [hp] at ht1
    unfold tDone; rw [hoth 8 (Ne.symm ho8)]; exact ht1
  -- Helper: playing a `Y`-leaf `y_i` in `s1` restores `yBlk ≤ yDone` (or `yDone = 1`) and drops `copyDef` by ≤ 1 more.
  have reply_y : ∀ (hy : (yDone s1 c < 2 ∧ yBlk s1 c ≤ yDone s1 c + 1) ∨ (yDone s1 c = 0 ∧ yBlk s1 c ≤ 3)),
      ∃ i : Fin 3,
        let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
        isLegal (XGraph H) s1 (pack c y) = true ∧
        rDone (play (XGraph H) s1 (pack c y)) c = rDone s1 c ∧
        tDone (play (XGraph H) s1 (pack c y)) c = tDone s1 c ∧
        vDone (play (XGraph H) s1 (pack c y)) c = vDone s1 c ∧
        yDone (play (XGraph H) s1 (pack c y)) c = yDone s1 c + 1 ∧
        yBlk (play (XGraph H) s1 (pack c y)) c = yBlk s1 c ∧
        vBlk (play (XGraph H) s1 (pack c y)) c = vBlk s1 c ∧
        copyDef s c st ≤ copyDef (play (XGraph H) s1 (pack c y)) c st + 2 := by
    intro hy
    obtain ⟨i, hyp, hleg⟩ := exists_legal_y H (nonRootwf_play H hwf (pack c o)) c hy
    let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
    obtain ⟨hr, ht, hv, _, hyb, hvb, hyd⟩ := yDone_play_leaf H c i hyp
    have hdef2 : copyDef s1 c st ≤ copyDef (play (XGraph H) s1 (pack c y)) c st + 1 := copyDef_play_ge H c st y hyp
    have hdef_goal : copyDef s c st ≤ copyDef (play (XGraph H) s1 (pack c y)) c st + 2 := by
      dsimp only [s1] at hdef1 hdef2 ⊢; omega
    exact ⟨i, hleg, hr, ht, hv, hyd, hyb, hvb, hdef_goal⟩
  have reply_v : vDone s c = 0 → vBlk s c = 0 → (o = 7 ∨ o = 9) →
      isLegal (XGraph H) s1 (pack c 10) = true ∧
      tDone (play (XGraph H) s1 (pack c 10)) c = tDone s1 c ∧
      vDone (play (XGraph H) s1 (pack c 10)) c = 1 ∧
      yDone (play (XGraph H) s1 (pack c 10)) c = yDone s1 c ∧
      yBlk (play (XGraph H) s1 (pack c 10)) c = yBlk s1 c ∧
      copyDef s c st ≤ copyDef (play (XGraph H) s1 (pack c 10)) c st + 2 := by
    intro hv0 hvb0 ho79
    have hvp0 : s.played (pack c 10) = false := by
      unfold vDone b2n at hv0; cases h : s.played (pack c 10) <;> simp [h] at hv0; rfl
    have hvp1 : s1.played (pack c 10) = false := by
      rw [hoth 10 (by rcases ho79 with rfl | rfl <;> decide)]; exact hvp0
    have hbl : s1.played (pack c 7) = false ∨ s1.played (pack c 9) = false := by
      unfold vBlk b2n at hvb0
      cases h7 : s.played (pack c 7) <;> cases h9 : s.played (pack c 9) <;> simp [h7, h9] at hvb0
      rcases ho79 with rfl | rfl
      · right; rw [hoth 9 (by decide)]; exact h9
      · left; rw [hoth 7 (by decide)]; exact h7
    have hleg := isLegal_v H (nonRootwf_play H hwf (pack c o)) c hvp1 hbl
    have ⟨hvs, hvo⟩ := counters_play_same H s1 c 10
    have hdef2 := copyDef_play_ge H c st 10 hvp1
    refine ⟨hleg,
      by unfold tDone; rw [hvo 8 (by decide)],
      by unfold vDone; rw [hvs]; rfl,
      by unfold yDone; rw [hvo 2 (by decide), hvo 4 (by decide), hvo 6 (by decide)],
      by unfold yBlk; rw [hvo 0 (by decide), hvo 1 (by decide), hvo 3 (by decide), hvo 5 (by decide)],
      by omega⟩
  have hy_mono : yDone s c ≤ yDone s1 c := by
    unfold yDone b2n
    have m : ∀ x : Fin 11, (s.played (pack c x) = true → s1.played (pack c x) = true) := fun x hx =>
      play_played_mono _ _ _ _ hx
    have bm : ∀ x : Fin 11, (if s.played (pack c x) = true then 1 else 0) ≤ (if s1.played (pack c x) = true then 1 else 0) := by
      intro x; cases hx : s.played (pack c x)
      · simp
      · rw [m x hx]; simp
    have := bm 2; have := bm 4; have := bm 6; omega
  have hv_mono : vDone s c ≤ vDone s1 c := by
    unfold vDone b2n
    cases h10 : s.played (pack c 10)
    · simp
    · rw [play_played_mono _ _ _ _ h10]; simp
  have hyb_le : yBlk s1 c ≤ yBlk s c + if o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5 then 1 else 0 := by
    by_cases ho : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · simp only [ho, ↓reduceIte]; unfold yBlk b2n
      rcases ho with rfl | rfl | rfl | rfl
      · rw [hself, hp, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)]; simp; omega
      · rw [hself, hp, hoth 0 (by decide), hoth 3 (by decide), hoth 5 (by decide)]; simp; omega
      · rw [hself, hp, hoth 0 (by decide), hoth 1 (by decide), hoth 5 (by decide)]; simp; omega
      · rw [hself, hp, hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide)]; simp
    · simp only [ho, ↓reduceIte, Nat.add_zero]; unfold yBlk
      have e0 : o ≠ 0 := fun h => ho (Or.inl h)
      have e1 : o ≠ 1 := fun h => ho (Or.inr (Or.inl h))
      have e3 : o ≠ 3 := fun h => ho (Or.inr (Or.inr (Or.inl h)))
      have e5 : o ≠ 5 := fun h => ho (Or.inr (Or.inr (Or.inr h)))
      rw [hoth 0 (Ne.symm e0), hoth 1 (Ne.symm e1), hoth 3 (Ne.symm e3), hoth 5 (Ne.symm e5)]; omega
  have hvb_le : vBlk s1 c ≤ vBlk s c + if o = 7 ∨ o = 9 then 1 else 0 := by
    by_cases ho : o = 7 ∨ o = 9
    · simp only [ho, ↓reduceIte]; unfold vBlk b2n
      rcases ho with rfl | rfl
      · rw [hself, hp, hoth 9 (by decide)]; simp; omega
      · rw [hself, hp, hoth 7 (by decide)]; simp
    · simp only [ho, ↓reduceIte, Nat.add_zero]; unfold vBlk
      have e7 : o ≠ 7 := fun h => ho (Or.inl h)
      have e9 : o ≠ 9 := fun h => ho (Or.inr h)
      rw [hoth 7 (Ne.symm e7), hoth 9 (Ne.symm e9)]; omega
  have hy_disj : ¬ ((o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5) ∧ (o = 7 ∨ o = 9)) := by
    rintro ⟨h1, h2⟩; rcases h1 with rfl|rfl|rfl|rfl <;> rcases h2 with h|h <;> cases h
  rcases hst with rfl | rfl | rfl
  · obtain ⟨ht1, hyc, hvc⟩ := hok
    by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · have hvb_eq : vBlk s1 c = vBlk s c := by
        have : ¬ (o = 7 ∨ o = 9) := fun h => hy_disj ⟨hoY, h⟩
        simp only [this, ↓reduceIte, Nat.add_zero] at hvb_le
        unfold vBlk at hvb_le ⊢
        rw [hoth 7 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide),
            hoth 9 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
      by_cases hyl : yDone s1 c < 2
      · right
        have hyc0 := hyc (by omega)
        simp only [hoY, ↓reduceIte] at hyb_le
        obtain ⟨i, hleg, _, ht2, hv2, hy2, hyb2, hvb2, hdef2⟩ := reply_y (Or.inl ⟨hyl, by omega⟩)
        exact ⟨⟨2 * i.val + 2, by omega⟩, hleg,
          ⟨ht2.trans (ht_eq ht1), fun _ => by omega, fun h => by rw [hvb2, hvb_eq]; exact hvc (by omega)⟩, hdef2⟩
      · left; exact ⟨⟨ht_eq ht1, fun h => by omega, fun h => by rw [hvb_eq]; exact hvc (by omega)⟩, hdef1⟩
    · by_cases hoV : o = 7 ∨ o = 9
      · have hyb_eq : yBlk s1 c = yBlk s c := by
          unfold yBlk; rw [hoth 0 (by rcases hoV with rfl|rfl <;> decide), hoth 1 (by rcases hoV with rfl|rfl <;> decide),
                           hoth 3 (by rcases hoV with rfl|rfl <;> decide), hoth 5 (by rcases hoV with rfl|rfl <;> decide)]
        by_cases hv0 : vDone s c = 0
        · right
          obtain ⟨hleg, ht2, hv2, hy2, hyb2, hdef2⟩ := reply_v hv0 (hvc hv0) hoV
          exact ⟨10, hleg, ⟨ht2.trans (ht_eq ht1), fun h => by rw [hyb2, hyb_eq]; rw [hy2] at h; have := hyc (by omega); omega, fun h => by omega⟩, hdef2⟩
        · left; exact ⟨⟨ht_eq ht1, fun h => by rw [hyb_eq]; have := hyc (by omega); omega, fun h => by omega⟩, hdef1⟩
      · left; simp only [hoY, hoV, ↓reduceIte, Nat.add_zero] at hyb_le hvb_le
        exact ⟨⟨ht_eq ht1, fun h => by have := hyc (by omega); omega, fun h => by have := hvc (by omega); omega⟩, hdef1⟩
  · obtain ⟨ht1, hyc, hvc⟩ := hok
    by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · have hvb_eq : vBlk s1 c = vBlk s c := by
        unfold vBlk; rw [hoth 7 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 9 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
      by_cases hyl : yDone s1 c = 0
      · right
        have hyc0 := hyc (by omega)
        simp only [hoY, ↓reduceIte] at hyb_le
        obtain ⟨i, hleg, _, ht2, hv2, hy2, hyb2, hvb2, hdef2⟩ := reply_y (Or.inr ⟨hyl, by omega⟩)
        exact ⟨⟨2 * i.val + 2, by omega⟩, hleg,
          ⟨ht2.trans (ht_eq ht1), fun h => by omega, fun h => by rw [hvb2, hvb_eq]; exact hvc (by omega)⟩, hdef2⟩
      · left; exact ⟨⟨ht_eq ht1, fun h => by omega, fun h => by rw [hvb_eq]; exact hvc (by omega)⟩, hdef1⟩
    · by_cases hoV : o = 7 ∨ o = 9
      · have hyb_eq : yBlk s1 c = yBlk s c := by
          unfold yBlk; rw [hoth 0 (by rcases hoV with rfl|rfl <;> decide), hoth 1 (by rcases hoV with rfl|rfl <;> decide),
                           hoth 3 (by rcases hoV with rfl|rfl <;> decide), hoth 5 (by rcases hoV with rfl|rfl <;> decide)]
        by_cases hv0 : vDone s c = 0
        · right
          obtain ⟨hleg, ht2, hv2, hy2, hyb2, hdef2⟩ := reply_v hv0 (hvc hv0) hoV
          exact ⟨10, hleg, ⟨ht2.trans (ht_eq ht1), fun h => by rw [hyb2, hyb_eq]; rw [hy2] at h; have := hyc (by omega); omega, fun h => by omega⟩, hdef2⟩
        · left; exact ⟨⟨ht_eq ht1, fun h => by rw [hyb_eq]; have := hyc (by omega); omega, fun h => by omega⟩, hdef1⟩
      · left; simp only [hoY, hoV, ↓reduceIte, Nat.add_zero] at hyb_le hvb_le
        exact ⟨⟨ht_eq ht1, fun h => by have := hyc (by omega); omega, fun h => by have := hvc (by omega); omega⟩, hdef1⟩
  · obtain ⟨ht1, hyc⟩ := hok
    by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · by_cases hyl : yDone s1 c < 2
      · right
        have hyc0 := hyc (by omega)
        simp only [hoY, ↓reduceIte] at hyb_le
        obtain ⟨i, hleg, _, ht2, hv2, hy2, hyb2, hvb2, hdef2⟩ := reply_y (Or.inl ⟨hyl, by omega⟩)
        exact ⟨⟨2 * i.val + 2, by omega⟩, hleg, ⟨ht2.trans (ht_eq ht1), fun _ => by omega⟩, hdef2⟩
      · left; exact ⟨⟨ht_eq ht1, fun h => by omega⟩, hdef1⟩
    · left; simp only [hoY, ↓reduceIte, Nat.add_zero] at hyb_le
      exact ⟨⟨ht_eq ht1, fun h => by have := hyc (by omega); omega⟩, hdef1⟩

theorem fresh_dom_move {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s) (c : Fin k) (hok : OkCopy s c .fresh) (o : Fin 11) :
    let s1 := play (XGraph H) s (pack c o)
    (o = 8 ∧ OkCopy s1 c .normal ∧ copyDef s c .fresh ≤ copyDef s1 c .normal + 1) ∨
    (∃ st' : CopySt, (st' = .normal ∨ st' = .waitY ∨ st' = .waitV) ∧
      isLegal (XGraph H) s1 (pack c 8) = true ∧
      OkCopy (play (XGraph H) s1 (pack c 8)) c st' ∧
      copyDef s c .fresh ≤ copyDef (play (XGraph H) s1 (pack c 8)) c st' + 2) := by
  intro s1
  have hdef_fresh : copyDef s c .fresh = 10 := by
    unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
    rw [hok 0, hok 1, hok 2, hok 3, hok 4, hok 5, hok 6, hok 7, hok 8, hok 9, hok 10]; decide
  have ⟨hself1, hoth1⟩ := counters_play_same H s c o
  by_cases ho8 : o = 8
  · left; subst ho8
    refine ⟨rfl, ?_, ?_⟩
    · refine ⟨by unfold tDone; rw [hself1]; rfl,
        fun _ => by unfold yBlk; rw [hoth1 0 (by decide), hoth1 1 (by decide), hoth1 3 (by decide), hoth1 5 (by decide), hok 0, hok 1, hok 3, hok 5]; simp [b2n],
        fun _ => by unfold vBlk; rw [hoth1 7 (by decide), hoth1 9 (by decide), hok 7, hok 9]; simp [b2n]⟩
    · rw [hdef_fresh]
      unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
      rw [hself1, hoth1 0 (by decide), hoth1 1 (by decide), hoth1 2 (by decide), hoth1 3 (by decide),
          hoth1 4 (by decide), hoth1 5 (by decide), hoth1 6 (by decide), hoth1 7 (by decide),
          hoth1 9 (by decide), hoth1 10 (by decide)]
      rw [hok 0, hok 1, hok 2, hok 3, hok 4, hok 5, hok 6, hok 7, hok 9, hok 10]; decide
  · right
    have ht1 : s1.played (pack c 8) = false := by rw [hoth1 8 (Ne.symm ho8)]; exact hok 8
    have hleg : isLegal (XGraph H) s1 (pack c 8) = true := by
      by_cases ho7 : o = 7
      · subst ho7
        refine isLegal_t H (nonRootwf_play H hwf (pack c 7)) c ht1 (Or.inr ⟨?_, ?_⟩)
        · rw [hoth1 0 (by decide)]; exact hok 0
        · rw [hoth1 9 (by decide)]; exact hok 9
      · refine isLegal_t H (nonRootwf_play H hwf (pack c o)) c ht1 (Or.inl ?_)
        rw [hoth1 7 (Ne.symm ho7)]; exact hok 7
    let s2 := play (XGraph H) s1 (pack c 8)
    have ⟨hself2, hoth2⟩ := counters_play_same H s1 c 8
    have hval : ∀ x : Fin 11, x ≠ 8 → s2.played (pack c x) = (if x = o then true else false) := by
      intro x hx; rw [hoth2 x hx]
      by_cases hxo : x = o
      · rw [hxo]; simp [s1, hself1]
      · simp [hxo, s1, hoth1 x hxo, hok x]
    have hdef_eval : ∀ (st : CopySt), (st = .normal ∨ st = .waitY ∨ st = .waitV) →
        8 ≤ copyDef s2 c st := by
      intro st hst
      have hyN : yNeed st = 2 := by rcases hst with rfl|rfl|rfl <;> rfl
      have hvN : vNeed st = 1 := by rcases hst with rfl|rfl|rfl <;> rfl
      unfold copyDef yDef rDone tDone vDone yDone sDone b2n
      rw [hyN, hvN, hself2,
          hval 0 (by decide), hval 1 (by decide), hval 2 (by decide), hval 3 (by decide),
          hval 4 (by decide), hval 5 (by decide), hval 6 (by decide), hval 7 (by decide),
          hval 9 (by decide), hval 10 (by decide)]
      rcases hst with rfl | rfl | rfl
      all_goals
        match o with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩
        | ⟨6, _⟩ | ⟨7, _⟩ | ⟨9, _⟩ | ⟨10, _⟩ => simp
        | ⟨8, _⟩ => exact absurd rfl ho8
    by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · refine ⟨.waitY, Or.inr (Or.inl rfl), hleg, ?_, by rw [hdef_fresh]; have := hdef_eval .waitY (Or.inr (Or.inl rfl)); dsimp only [s2] at this; omega⟩
      refine ⟨by unfold tDone; rw [hself2]; rfl, ?_, ?_, ?_⟩
      · unfold yDone; rw [hval 2 (by decide), hval 4 (by decide), hval 6 (by decide)]
        rcases hoY with rfl|rfl|rfl|rfl <;> simp [b2n]
      · unfold yBlk; rw [hval 0 (by decide), hval 1 (by decide), hval 3 (by decide), hval 5 (by decide)]
        rcases hoY with rfl|rfl|rfl|rfl <;> simp [b2n]
      · intro _; unfold vBlk; rw [hval 7 (by decide), hval 9 (by decide)]
        rcases hoY with rfl|rfl|rfl|rfl <;> simp [b2n]
    · by_cases hoV : o = 7 ∨ o = 9
      · refine ⟨.waitV, Or.inr (Or.inr rfl), hleg, ?_, by rw [hdef_fresh]; have := hdef_eval .waitV (Or.inr (Or.inr rfl)); dsimp only [s2] at this; omega⟩
        refine ⟨by unfold tDone; rw [hself2]; rfl, ?_, ?_, ?_⟩
        · unfold vDone; rw [hval 10 (by decide)]; rcases hoV with rfl|rfl <;> simp [b2n]
        · unfold vBlk; rw [hval 7 (by decide), hval 9 (by decide)]; rcases hoV with rfl|rfl <;> simp [b2n]
        · intro _; unfold yBlk; rw [hval 0 (by decide), hval 1 (by decide), hval 3 (by decide), hval 5 (by decide)]
          rcases hoV with rfl|rfl <;> simp [b2n]
      · refine ⟨.normal, Or.inl rfl, hleg, ?_, by rw [hdef_fresh]; have := hdef_eval .normal (Or.inl rfl); dsimp only [s2] at this; omega⟩
        refine ⟨by unfold tDone; rw [hself2]; rfl, ?_, ?_⟩
        · intro _; unfold yBlk; rw [hval 0 (by decide), hval 1 (by decide), hval 3 (by decide), hval 5 (by decide)]
          rcases o with ⟨ov, ho⟩
          match ov with
          | 2 | 4 | 6 | 10 => simp [b2n]
          | 0 | 1 | 3 | 5 => exact absurd (by simp) hoY
          | 7 | 9 => exact absurd (by simp) hoV
          | 8 => exact absurd rfl ho8
        · intro _; unfold vBlk; rw [hval 7 (by decide), hval 9 (by decide)]
          rcases o with ⟨ov, ho⟩
          match ov with
          | 2 | 4 | 6 | 10 => simp [b2n]
          | 0 | 1 | 3 | 5 => exact absurd (by simp) hoY
          | 7 | 9 => exact absurd (by simp) hoV
          | 8 => exact absurd rfl ho8

theorem wait_dom_move {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s) (c : Fin k) (st : CopySt) (hst : st = .waitY ∨ st = .waitV)
    (hok : OkCopy s c st) (o : Fin 11) (hp : s.played (pack c o) = false) :
    let s1 := play (XGraph H) s (pack c o)
    (∃ st', (st' = st ∨ st' = .normal) ∧ OkCopy s1 c st' ∧ copyDef s c st ≤ copyDef s1 c st' + 1) ∨
    (∃ r : Fin 11, isLegal (XGraph H) s1 (pack c r) = true ∧
      OkCopy (play (XGraph H) s1 (pack c r)) c st ∧
      copyDef s c st ≤ copyDef (play (XGraph H) s1 (pack c r)) c st + 2) ∨
    (∃ stR, stR = (if st = .waitY then .redY else .redV) ∧
      OkCopy s1 c stR ∧ copyDef s c st ≤ copyDef s1 c stR + 2) := by
  intro s1
  have hdef1 : copyDef s c st ≤ copyDef s1 c st + 1 := copyDef_play_ge H c st o hp
  have ⟨hself, hoth⟩ := counters_play_same H s c o
  rcases hst with rfl | rfl
  · obtain ⟨ht1, hy0, hyb1, hvc⟩ := hok
    have ht_eq : tDone s1 c = 1 := by
      have ho8 : o ≠ 8 := by intro he; subst he; unfold tDone b2n at ht1; simp [hp] at ht1
      unfold tDone; rw [hoth 8 (Ne.symm ho8)]; exact ht1
    by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
    · right; right
      refine ⟨.redY, rfl, ?_, ?_⟩
      · refine ⟨ht_eq, ?_, ?_⟩
        · intro _; unfold yBlk b2n at hyb1 ⊢
          rcases hoY with rfl|rfl|rfl|rfl
          · have h0t : s1.played (pack c 0) = true := hself
            have hp0 : s.played (pack c 0) = false := hp
            rw [h0t, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)]; rw [hp0] at hyb1; simp at hyb1 ⊢; omega
          · have h1t : s1.played (pack c 1) = true := hself
            have hp1 : s.played (pack c 1) = false := hp
            rw [h1t, hoth 0 (by decide), hoth 3 (by decide), hoth 5 (by decide)]; rw [hp1] at hyb1; simp at hyb1 ⊢; omega
          · have h3t : s1.played (pack c 3) = true := hself
            have hp3 : s.played (pack c 3) = false := hp
            rw [h3t, hoth 0 (by decide), hoth 1 (by decide), hoth 5 (by decide)]; rw [hp3] at hyb1; simp at hyb1 ⊢; omega
          · have h5t : s1.played (pack c 5) = true := hself
            have hp5 : s.played (pack c 5) = false := hp
            rw [h5t, hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide)]; rw [hp5] at hyb1; simp at hyb1 ⊢; omega
        · intro h; unfold vBlk; rw [hoth 7 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 9 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
          apply hvc; unfold vDone at h ⊢; rw [hoth 10 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)] at h; exact h
      · have hy_eq : yDone s1 c = 0 := by
          unfold yDone; rw [hoth 2 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide),
                            hoth 4 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide),
                            hoth 6 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]; exact hy0
        have hv_eq : vDone s1 c = vDone s c := by
          unfold vDone; rw [hoth 10 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
        have hdef_s : copyDef s c .waitY = (5 - sDone s c) + (1 - vDone s c) + (if rDone s c = 1 then 2 else 3) := by
          unfold copyDef yDef yNeed vNeed; rw [ht1, hy0]; have := vDone_le_1 s c
          by_cases hr : rDone s c = 1 <;> simp [hr, Nat.min_def] <;> split <;> omega
        have hdef_s1 : copyDef s1 c .redY = (5 - sDone s1 c) + (1 - vDone s c) + (if rDone s1 c = 1 then 1 else 2) := by
          unfold copyDef yDef yNeed vNeed; rw [ht_eq, hy_eq, hv_eq]; have := vDone_le_1 s c
          by_cases hr : rDone s1 c = 1 <;> simp [hr, Nat.min_def] <;> split <;> omega
        rw [hdef_s, hdef_s1]
        have := sDone_le_5 s c; have := rDone_le_1 s c
        rcases hoY with rfl | rfl | rfl | rfl
        · have hs_eq : sDone s1 c = sDone s c := by
            unfold sDone; rw [hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]
          have hr0 : rDone s c = 0 := by unfold rDone b2n; simp [hp]
          have hr1 : rDone s1 c = 1 := by unfold rDone; rw [hself]; rfl
          rw [hs_eq, hr0, hr1]; simp
        · have hs_eq : sDone s1 c = sDone s c + 1 := by
            have h1t : s1.played (pack c 1) = true := hself; have hp1 : s.played (pack c 1) = false := hp
            unfold sDone b2n; rw [h1t, hp1, hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
          have hr_eq : rDone s1 c = rDone s c := by unfold rDone; rw [hoth 0 (by decide)]
          rw [hs_eq, hr_eq]; split <;> omega
        · have hs_eq : sDone s1 c = sDone s c + 1 := by
            have h3t : s1.played (pack c 3) = true := hself; have hp3 : s.played (pack c 3) = false := hp
            unfold sDone b2n; rw [h3t, hp3, hoth 1 (by decide), hoth 5 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
          have hr_eq : rDone s1 c = rDone s c := by unfold rDone; rw [hoth 0 (by decide)]
          rw [hs_eq, hr_eq]; split <;> omega
        · have hs_eq : sDone s1 c = sDone s c + 1 := by
            have h5t : s1.played (pack c 5) = true := hself; have hp5 : s.played (pack c 5) = false := hp
            unfold sDone b2n; rw [h5t, hp5, hoth 1 (by decide), hoth 3 (by decide), hoth 7 (by decide), hoth 9 (by decide)]; simp; omega
          have hr_eq : rDone s1 c = rDone s c := by unfold rDone; rw [hoth 0 (by decide)]
          rw [hs_eq, hr_eq]; split <;> omega
    · by_cases hoV : o = 7 ∨ o = 9
      · have hy_eq : yDone s1 c = 0 := by
          unfold yDone; rw [hoth 2 (by rcases hoV with rfl|rfl <;> decide), hoth 4 (by rcases hoV with rfl|rfl <;> decide), hoth 6 (by rcases hoV with rfl|rfl <;> decide)]; exact hy0
        have hyb_eq : yBlk s1 c = 1 := by
          unfold yBlk; rw [hoth 0 (by rcases hoV with rfl|rfl <;> decide), hoth 1 (by rcases hoV with rfl|rfl <;> decide),
                           hoth 3 (by rcases hoV with rfl|rfl <;> decide), hoth 5 (by rcases hoV with rfl|rfl <;> decide)]; exact hyb1
        by_cases hv0 : vDone s c = 0
        · right; left
          have hvp0 : s.played (pack c 10) = false := by unfold vDone b2n at hv0; cases h : s.played (pack c 10) <;> simp [h] at hv0; rfl
          have hvp1 : s1.played (pack c 10) = false := by rw [hoth 10 (by rcases hoV with rfl|rfl <;> decide)]; exact hvp0
          have hvb0 := hvc hv0
          have hbl : s1.played (pack c 7) = false ∨ s1.played (pack c 9) = false := by
            unfold vBlk b2n at hvb0; cases h7 : s.played (pack c 7) <;> cases h9 : s.played (pack c 9) <;> simp [h7, h9] at hvb0
            rcases hoV with rfl|rfl
            · right; rw [hoth 9 (by decide)]; exact h9
            · left; rw [hoth 7 (by decide)]; exact h7
          have hleg := isLegal_v H (nonRootwf_play H hwf (pack c o)) c hvp1 hbl
          have ⟨hvs, hvo⟩ := counters_play_same H s1 c 10
          have hdef2 := copyDef_play_ge H c .waitY 10 hvp1
          refine ⟨10, hleg, ⟨by unfold tDone; rw [hvo 8 (by decide)]; exact ht_eq,
            by unfold yDone; rw [hvo 2 (by decide), hvo 4 (by decide), hvo 6 (by decide)]; exact hy_eq,
            by unfold yBlk; rw [hvo 0 (by decide), hvo 1 (by decide), hvo 3 (by decide), hvo 5 (by decide)]; exact hyb_eq,
            fun h => by unfold vDone at h; rw [hvs] at h; cases h⟩, by omega⟩
        · left; exact ⟨.waitY, Or.inl rfl, ⟨ht_eq, hy_eq, hyb_eq, fun h => by
            unfold vDone at h; rw [hoth 10 (by rcases hoV with rfl|rfl <;> decide)] at h; exact absurd h hv0⟩, hdef1⟩
      · by_cases hoL : o = 2 ∨ o = 4 ∨ o = 6
        · left
          have hy_eq : yDone s1 c = 1 := by
            unfold yDone b2n; rcases hoL with rfl|rfl|rfl
            · have hy0' : (if s.played (pack c 2) = true then 1 else 0) + (if s.played (pack c 4) = true then 1 else 0) + (if s.played (pack c 6) = true then 1 else 0) = 0 := hy0
              simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hy0'
              rw [hself, hoth 4 (by decide), hoth 6 (by decide)]; simp; omega
            · have hy0' : (if s.played (pack c 2) = true then 1 else 0) + (if s.played (pack c 4) = true then 1 else 0) + (if s.played (pack c 6) = true then 1 else 0) = 0 := hy0
              simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hy0'
              rw [hself, hoth 2 (by decide), hoth 6 (by decide)]
              have h2 : s.played (pack c 2) = false := by cases h : s.played (pack c 2) <;> simp [h] at hy0' ⊢
              have h6 : s.played (pack c 6) = false := by cases h : s.played (pack c 6) <;> simp [h] at hy0' ⊢
              simp [h2, h6]
            · have hy0' : (if s.played (pack c 2) = true then 1 else 0) + (if s.played (pack c 4) = true then 1 else 0) + (if s.played (pack c 6) = true then 1 else 0) = 0 := hy0
              simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hy0'
              rw [hself, hoth 2 (by decide), hoth 4 (by decide)]
              have h2 : s.played (pack c 2) = false := by cases h : s.played (pack c 2) <;> simp [h] at hy0' ⊢
              have h4 : s.played (pack c 4) = false := by cases h : s.played (pack c 4) <;> simp [h] at hy0' ⊢
              simp [h2, h4]
          have hyb_eq : yBlk s1 c = 1 := by
            unfold yBlk; rw [hoth 0 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 1 (by rcases hoL with rfl|rfl|rfl <;> decide),
                             hoth 3 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 5 (by rcases hoL with rfl|rfl|rfl <;> decide)]; exact hyb1
          have hvb_eq : vBlk s1 c = vBlk s c := by
            unfold vBlk; rw [hoth 7 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 9 (by rcases hoL with rfl|rfl|rfl <;> decide)]
          have hv_eq : vDone s1 c = vDone s c := by
            unfold vDone; rw [hoth 10 (by rcases hoL with rfl|rfl|rfl <;> decide)]
          refine ⟨.normal, Or.inr rfl, ⟨ht_eq, fun _ => by omega, fun h => by rw [hvb_eq]; exact hvc (hv_eq ▸ h)⟩, ?_⟩
          have : copyDef s1 c .normal = copyDef s1 c .waitY := rfl
          rw [this]; exact hdef1
        · left
          have ho10 : o = 10 := by
            match o with
            | ⟨10, _⟩ => rfl
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => exact absurd (by simp) hoY
            | ⟨7, _⟩ | ⟨9, _⟩ => exact absurd (by simp) hoV
            | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => exact absurd (by simp) hoL
            | ⟨8, _⟩ => exact absurd ht1 (by unfold tDone b2n; rw [show (8 : Fin 11) = ⟨8, by omega⟩ from rfl, hp]; decide)
          subst ho10
          refine ⟨.waitY, Or.inl rfl, ⟨ht_eq,
            by unfold yDone; rw [hoth 2 (by decide), hoth 4 (by decide), hoth 6 (by decide)]; exact hy0,
            by unfold yBlk; rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)]; exact hyb1,
            fun h => by unfold vDone at h; rw [hself] at h; cases h⟩, hdef1⟩
  · obtain ⟨ht1, hv0, hvb1, hyc⟩ := hok
    have ht_eq : tDone s1 c = 1 := by
      have ho8 : o ≠ 8 := by intro he; subst he; unfold tDone b2n at ht1; simp [hp] at ht1
      unfold tDone; rw [hoth 8 (Ne.symm ho8)]; exact ht1
    by_cases hoV : o = 7 ∨ o = 9
    · right; right
      refine ⟨.redV, rfl, ?_, ?_⟩
      · refine ⟨ht_eq, fun h => by
          have hy_eq : yDone s1 c = yDone s c := by
            unfold yDone; rw [hoth 2 (by rcases hoV with rfl|rfl <;> decide), hoth 4 (by rcases hoV with rfl|rfl <;> decide), hoth 6 (by rcases hoV with rfl|rfl <;> decide)]
          have hyb_eq : yBlk s1 c = yBlk s c := by
            unfold yBlk; rw [hoth 0 (by rcases hoV with rfl|rfl <;> decide), hoth 1 (by rcases hoV with rfl|rfl <;> decide),
                             hoth 3 (by rcases hoV with rfl|rfl <;> decide), hoth 5 (by rcases hoV with rfl|rfl <;> decide)]
          rw [hyb_eq, hy_eq]; exact hyc (hy_eq ▸ h)⟩
      · have hs_eq : sDone s1 c = sDone s c + 1 := by
          unfold sDone b2n; rcases hoV with rfl|rfl
          · rw [hself, hp, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 9 (by decide)]; simp; omega
          · rw [hself, hp, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), hoth 7 (by decide)]; simp
        have hy_eq : yDone s1 c = yDone s c := by
          unfold yDone; rw [hoth 2 (by rcases hoV with rfl|rfl <;> decide), hoth 4 (by rcases hoV with rfl|rfl <;> decide), hoth 6 (by rcases hoV with rfl|rfl <;> decide)]
        have hr_eq : rDone s1 c = rDone s c := by
          unfold rDone; rw [hoth 0 (by rcases hoV with rfl|rfl <;> decide)]
        unfold copyDef yDef yNeed vNeed
        rw [ht1, ht_eq, hv0, hs_eq, hy_eq, hr_eq]; have := sDone_le_5 s c; simp only [Nat.min_def, Nat.max_def]; repeat (first | omega | split)
    · by_cases hoY : o = 0 ∨ o = 1 ∨ o = 3 ∨ o = 5
      · have hv_eq : vDone s1 c = 0 := by unfold vDone; rw [hoth 10 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]; exact hv0
        have hvb_eq : vBlk s1 c = 1 := by
          unfold vBlk; rw [hoth 7 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 9 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]; exact hvb1
        by_cases hyl : yDone s c < 2
        · right; left
          have hyc0 := hyc hyl
          have hyb_le : yBlk s1 c ≤ yDone s c + 1 := by
            unfold yBlk b2n; rcases hoY with rfl|rfl|rfl|rfl
            · have h0t : s1.played (pack c 0) = true := hself
              have hp0 : s.played (pack c 0) = false := hp
              rw [h0t, hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)]
              unfold yBlk b2n at hyc0; rw [hp0] at hyc0; simp at hyc0 ⊢; omega
            · have h1t : s1.played (pack c 1) = true := hself
              have hp1 : s.played (pack c 1) = false := hp
              rw [h1t, hoth 0 (by decide), hoth 3 (by decide), hoth 5 (by decide)]
              unfold yBlk b2n at hyc0; rw [hp1] at hyc0; simp at hyc0 ⊢; omega
            · have h3t : s1.played (pack c 3) = true := hself
              have hp3 : s.played (pack c 3) = false := hp
              rw [h3t, hoth 0 (by decide), hoth 1 (by decide), hoth 5 (by decide)]
              unfold yBlk b2n at hyc0; rw [hp3] at hyc0; simp at hyc0 ⊢; omega
            · have h5t : s1.played (pack c 5) = true := hself
              have hp5 : s.played (pack c 5) = false := hp
              rw [h5t, hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide)]
              unfold yBlk b2n at hyc0; rw [hp5] at hyc0; simp at hyc0 ⊢; omega
          have hy_eq : yDone s1 c = yDone s c := by
            unfold yDone; rw [hoth 2 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 4 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 6 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
          obtain ⟨i, hyp, hleg⟩ := exists_legal_y H (nonRootwf_play H hwf (pack c o)) c (Or.inl ⟨by dsimp only [s1] at hy_eq; omega, by dsimp only [s1] at hy_eq hyb_le; omega⟩)
          let y : Fin 11 := ⟨2 * i.val + 2, by omega⟩
          obtain ⟨_, ht2, hv2, _, hyb2, hvb2, hyd2⟩ := yDone_play_leaf H c i hyp
          have hdef2 : copyDef s1 c .waitV ≤ copyDef (play (XGraph H) s1 (pack c y)) c .waitV + 1 := copyDef_play_ge H c .waitV y hyp
          exact ⟨y, hleg, ⟨by rw [ht2]; exact ht_eq, by rw [hv2]; exact hv_eq, by rw [hvb2]; exact hvb_eq, fun _ => by dsimp only [s1, y] at hy_eq hyb_le hyd2 hyb2 ⊢; omega⟩, by dsimp only [s1] at hdef1 hdef2 ⊢; omega⟩
        · left
          have hy_eq : yDone s1 c = yDone s c := by
            unfold yDone; rw [hoth 2 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 4 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide), hoth 6 (by rcases hoY with rfl|rfl|rfl|rfl <;> decide)]
          exact ⟨.waitV, Or.inl rfl, ⟨ht_eq, hv_eq, hvb_eq, fun h => by omega⟩, hdef1⟩
      · by_cases ho10 : o = 10
        · left; subst ho10
          refine ⟨.normal, Or.inr rfl, ⟨ht_eq,
            fun h => by
              have hy_eq : yDone s1 c = yDone s c := by unfold yDone; rw [hoth 2 (by decide), hoth 4 (by decide), hoth 6 (by decide)]
              have hyb_eq : yBlk s1 c = yBlk s c := by unfold yBlk; rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide)]
              rw [hyb_eq]; rw [hy_eq] at h ⊢; exact hyc h,
            fun h => by unfold vDone at h; rw [hself] at h; cases h⟩, hdef1⟩
        · left
          have hoL : o = 2 ∨ o = 4 ∨ o = 6 := by
            match o with
            | ⟨2, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => simp
            | ⟨7, _⟩ | ⟨9, _⟩ => exact absurd (by simp) hoV
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => exact absurd (by simp) hoY
            | ⟨10, _⟩ => exact absurd rfl ho10
            | ⟨8, _⟩ => exact absurd ht1 (by unfold tDone b2n; rw [show (8 : Fin 11) = ⟨8, by omega⟩ from rfl, hp]; decide)
          refine ⟨.waitV, Or.inl rfl, ⟨ht_eq,
            by unfold vDone; rw [hoth 10 (by rcases hoL with rfl|rfl|rfl <;> decide)]; exact hv0,
            by unfold vBlk; rw [hoth 7 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 9 (by rcases hoL with rfl|rfl|rfl <;> decide)]; exact hvb1,
            fun h => by
              have hyb_eq : yBlk s1 c = yBlk s c := by
                unfold yBlk; rw [hoth 0 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 1 (by rcases hoL with rfl|rfl|rfl <;> decide),
                                 hoth 3 (by rcases hoL with rfl|rfl|rfl <;> decide), hoth 5 (by rcases hoL with rfl|rfl|rfl <;> decide)]
              have hy_ge : yDone s c ≤ yDone s1 c := by
                unfold yDone b2n; rcases hoL with rfl|rfl|rfl
                · rw [hself, hoth 4 (by decide), hoth 6 (by decide)]; simp [hp]
                · rw [hself, hoth 2 (by decide), hoth 6 (by decide)]; simp [hp]
                · rw [hself, hoth 2 (by decide), hoth 4 (by decide)]; simp [hp]
              have := hyc (by omega); omega⟩, hdef1⟩

theorem pair_dom_move_left {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s) (c1 c2 : Fin k) (hne : c1 ≠ c2) (st1 st2 : CopySt)
    (hok : OkPair s c1 c2 st1 st2) (o : Fin 11) (hp : s.played (pack c1 o) = false) :
    let s1 := play (XGraph H) s (pack c1 o)
    (∃ st1' st2', OkPair s1 c1 c2 st1' st2' ∧
      pairBudget s c1 c2 st1 st2 ≤ pairBudget s1 c1 c2 st1' st2' + 1) ∨
    (∃ (rc : Fin k) (r : Fin 11) (st1' st2' : CopySt),
      (rc = c1 ∨ rc = c2) ∧
      isLegal (XGraph H) s1 (pack rc r) = true ∧
      OkPair (play (XGraph H) s1 (pack rc r)) c1 c2 st1' st2' ∧
      pairBudget s c1 c2 st1 st2 ≤ pairBudget (play (XGraph H) s1 (pack rc r)) c1 c2 st1' st2' + 2) := by
  intro s1
  have heq2 := counters_play_diff H s hne o
  have hok2_1 := okCopy_of_eq heq2 hok.2.1
  have hdef2_1 := copyDef_of_eq heq2 (st := st2)
  have hwf1 := nonRootwf_play H hwf (pack c1 o)
  -- Helper when `st1` turns into `redY`/`redV` (drop ≤ 2) and `st2` is clean!
  have handle_wait_red : ∀ (stR : CopySt), isRedSt stR = true →
      isCleanSt st1 = true → isCleanSt st2 = true →
      OkCopy s1 c1 stR → copyDef s c1 st1 ≤ copyDef s1 c1 stR + 2 →
      (∃ st1' st2', OkPair s1 c1 c2 st1' st2' ∧
        pairBudget s c1 c2 st1 st2 ≤ pairBudget s1 c1 c2 st1' st2' + 1) ∨
      (∃ (rc : Fin k) (r : Fin 11) (st1' st2' : CopySt),
        (rc = c1 ∨ rc = c2) ∧
        isLegal (XGraph H) s1 (pack rc r) = true ∧
        OkPair (play (XGraph H) s1 (pack rc r)) c1 c2 st1' st2' ∧
        pairBudget s c1 c2 st1 st2 ≤ pairBudget (play (XGraph H) s1 (pack rc r)) c1 c2 st1' st2' + 2) := by
    intro stR hred hc1 hc2 hokR hdrop
    cases st2 with
    | normal =>
      left; refine ⟨stR, .normal, ⟨hokR, hok2_1, Or.inr (Or.inl ⟨hred, rfl⟩)⟩, ?_⟩
      dsimp only [pairBudget]
      have hfR : isCleanSt stR = false := by cases stR <;> simp [isRedSt, isCleanSt] at hred ⊢
      rw [hc1, hfR]; simp only [isCleanSt, Bool.and_self, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [hdef2_1]; omega
    | fresh | waitY | waitV =>
      right
      have hpos2 : 0 < copyDef s1 c2 _ := copyDef_pos_of_clean_nonnormal hok2_1 (by simp)
      obtain ⟨r, hleg, hok2', hdec2⟩ := exists_upgrade_or_spare H hwf1 c2 _ hok2_1 hpos2
      have heq1 := counters_play_diff H s1 (Ne.symm hne) r
      refine ⟨c2, r, stR, .normal, Or.inr rfl, hleg,
        ⟨okCopy_of_eq heq1 hokR, hok2', Or.inr (Or.inl ⟨hred, rfl⟩)⟩, ?_⟩
      dsimp only [pairBudget]
      have hfR : isCleanSt stR = false := by cases stR <;> simp [isRedSt, isCleanSt] at hred ⊢
      rw [hc1, hfR, copyDef_of_eq heq1]
      simp only [isCleanSt, Bool.and_self, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      have hdec2' : copyDef (play (XGraph H) s1 (pack c2 r)) c2 .normal + 1 = copyDef s1 c2 _ := hdec2
      dsimp only [s1] at hdef2_1 hdec2' hdrop ⊢; rw [hdef2_1] at hdec2'; omega
    | redY | redV => simp [isCleanSt] at hc2
  cases st1 with
  | normal =>
    rcases normal_like_dom_move H hwf c1 .normal (Or.inl rfl) hok.1 o hp with
      ⟨hok1', hdrop⟩ | ⟨r, hleg, hok1', hdrop⟩
    · left; refine ⟨.normal, st2, ⟨hok1', hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .normal && isCleanSt st2 then _ else _) ≤ (if isCleanSt .normal && isCleanSt st2 then _ else _) + 1
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [hdef2_1]; split <;> omega
    · right; have heq2' := counters_play_diff H s1 hne r
      refine ⟨c1, r, .normal, st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .normal && isCleanSt st2 then _ else _) ≤ (if isCleanSt .normal && isCleanSt st2 then _ else _) + 2
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [copyDef_of_eq heq2', hdef2_1]; split <;> omega
  | redY =>
    rcases normal_like_dom_move H hwf c1 .redY (Or.inr (Or.inl rfl)) hok.1 o hp with
      ⟨hok1', hdrop⟩ | ⟨r, hleg, hok1', hdrop⟩
    · left; refine ⟨.redY, st2, ⟨hok1', hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .redY && isCleanSt st2 then _ else _) ≤ (if isCleanSt .redY && isCleanSt st2 then _ else _) + 1
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [hdef2_1]; split <;> omega
    · right; have heq2' := counters_play_diff H s1 hne r
      refine ⟨c1, r, .redY, st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .redY && isCleanSt st2 then _ else _) ≤ (if isCleanSt .redY && isCleanSt st2 then _ else _) + 2
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [copyDef_of_eq heq2', hdef2_1]; split <;> omega
  | redV =>
    rcases normal_like_dom_move H hwf c1 .redV (Or.inr (Or.inr rfl)) hok.1 o hp with
      ⟨hok1', hdrop⟩ | ⟨r, hleg, hok1', hdrop⟩
    · left; refine ⟨.redV, st2, ⟨hok1', hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .redV && isCleanSt st2 then _ else _) ≤ (if isCleanSt .redV && isCleanSt st2 then _ else _) + 1
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [hdef2_1]; split <;> omega
    · right; have heq2' := counters_play_diff H s1 hne r
      refine ⟨c1, r, .redV, st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, hok.2.2⟩, ?_⟩
      change (if isCleanSt .redV && isCleanSt st2 then _ else _) ≤ (if isCleanSt .redV && isCleanSt st2 then _ else _) + 2
      dsimp only [s1] at hdef2_1 hdrop ⊢; rw [copyDef_of_eq heq2', hdef2_1]; split <;> omega
  | fresh =>
    have hc2 : isCleanSt st2 = true := by
      rcases hok.2.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; cases h; cases h
    rcases fresh_dom_move H hwf c1 hok.1 o with
      ⟨_, hok1', hdrop⟩ | ⟨st1', hst1', hleg, hok1', hdrop⟩
    · left; refine ⟨.normal, st2, ⟨hok1', hok2_1, Or.inl ⟨rfl, hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .fresh ≤ copyDef s1 c1 .normal + 1 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [hdef2_1]; omega
    · right; have heq2' := counters_play_diff H s1 hne 8
      have hc1' : isCleanSt st1' = true := by rcases hst1' with rfl|rfl|rfl <;> rfl
      refine ⟨c1, 8, st1', st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, Or.inl ⟨hc1', hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc1', hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .fresh ≤ copyDef (play (XGraph H) s1 (pack c1 8)) c1 st1' + 2 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [copyDef_of_eq heq2', hdef2_1]; omega
  | waitY =>
    have hc2 : isCleanSt st2 = true := by
      rcases hok.2.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; cases h; cases h
    rcases wait_dom_move H hwf c1 .waitY (Or.inl rfl) hok.1 o hp with
      ⟨st1', hst1', hok1', hdrop⟩ | ⟨r, hleg, hok1', hdrop⟩ | ⟨stR, rfl, hokR, hdrop⟩
    · left; have hc1' : isCleanSt st1' = true := by rcases hst1' with rfl|rfl <;> rfl
      refine ⟨st1', st2, ⟨hok1', hok2_1, Or.inl ⟨hc1', hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc1', hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .waitY ≤ copyDef s1 c1 st1' + 1 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [hdef2_1]; omega
    · right; have heq2' := counters_play_diff H s1 hne r
      refine ⟨c1, r, .waitY, st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, Or.inl ⟨rfl, hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .waitY ≤ copyDef (play (XGraph H) s1 (pack c1 r)) c1 .waitY + 2 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [copyDef_of_eq heq2', hdef2_1]; omega
    · exact handle_wait_red .redY rfl rfl hc2 hokR hdrop
  | waitV =>
    have hc2 : isCleanSt st2 = true := by
      rcases hok.2.2 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; exact h; cases h; cases h
    rcases wait_dom_move H hwf c1 .waitV (Or.inr rfl) hok.1 o hp with
      ⟨st1', hst1', hok1', hdrop⟩ | ⟨r, hleg, hok1', hdrop⟩ | ⟨stR, rfl, hokR, hdrop⟩
    · left; have hc1' : isCleanSt st1' = true := by rcases hst1' with rfl|rfl <;> rfl
      refine ⟨st1', st2, ⟨hok1', hok2_1, Or.inl ⟨hc1', hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc1', hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .waitV ≤ copyDef s1 c1 st1' + 1 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [hdef2_1]; omega
    · right; have heq2' := counters_play_diff H s1 hne r
      refine ⟨c1, r, .waitV, st2, Or.inl rfl, hleg, ⟨hok1', okCopy_of_eq heq2' hok2_1, Or.inl ⟨rfl, hc2⟩⟩, ?_⟩
      dsimp only [pairBudget]; rw [hc2]; simp only [isCleanSt, Bool.true_and, ↓reduceIte]
      have hdrop' : copyDef s c1 .waitV ≤ copyDef (play (XGraph H) s1 (pack c1 r)) c1 .waitV + 2 := hdrop
      dsimp only [s1] at hdef2_1 hdrop' ⊢; rw [copyDef_of_eq heq2', hdef2_1]; omega
    · exact handle_wait_red .redV rfl rfl hc2 hokR hdrop

theorem dom_move_in_slot {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hwf : NonRootwf H s)
    (sl : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))
    (hdj : (slotCopies sl).Nodup) (hok : slotOk s sl)
    (c : Fin k) (hc : c ∈ slotCopies sl) (o : Fin 11) (hp : s.played (pack c o) = false) :
    let s1 := play (XGraph H) s (pack c o)
    (∃ sl', slotCopies sl' = slotCopies sl ∧ slotOk s1 sl' ∧ slotBudget s sl ≤ slotBudget s1 sl' + 1) ∨
    (∃ (rc : Fin k) (r : Fin 11) (sl' : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)),
      rc ∈ slotCopies sl ∧ isLegal (XGraph H) s1 (pack rc r) = true ∧
      slotCopies sl' = slotCopies sl ∧ slotOk (play (XGraph H) s1 (pack rc r)) sl' ∧
      slotBudget s sl ≤ slotBudget (play (XGraph H) s1 (pack rc r)) sl' + 2) := by
  intro s1
  cases sl with
  | inl p =>
    obtain ⟨c0, st⟩ := p
    have hce : c = c0 := by simp [slotCopies] at hc; exact hc
    subst hce
    cases st with
    | fresh =>
      rcases fresh_dom_move H hwf c hok o with ⟨_, hok', hdrop⟩ | ⟨st', hst', hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inl (c, .normal), rfl, hok', by dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; simp at hdrop ⊢; omega⟩
      · right; refine ⟨c, 8, Sum.inl (c, st'), List.mem_cons_self, hleg, rfl, hok', ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; rcases hst' with rfl|rfl|rfl <;> simp at hdrop ⊢ <;> omega
    | waitY =>
      rcases wait_dom_move H hwf c .waitY (Or.inl rfl) hok o hp with
        ⟨st', hst', hok', hdrop⟩ | ⟨r, hleg, hok', hdrop⟩ | ⟨stR, rfl, hokR, hdrop⟩
      · left; refine ⟨Sum.inl (c, st'), rfl, hok', ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; rcases hst' with rfl|rfl <;> simp at hdrop ⊢ <;> omega
      · right; refine ⟨c, r, Sum.inl (c, .waitY), List.mem_cons_self, hleg, rfl, hok', ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; simp at hdrop ⊢; omega
      · left; refine ⟨Sum.inl (c, .redY), rfl, hokR, ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; simp at hdrop ⊢; omega
    | waitV =>
      rcases wait_dom_move H hwf c .waitV (Or.inr rfl) hok o hp with
        ⟨st', hst', hok', hdrop⟩ | ⟨r, hleg, hok', hdrop⟩ | ⟨stR, rfl, hokR, hdrop⟩
      · left; refine ⟨Sum.inl (c, st'), rfl, hok', ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; rcases hst' with rfl|rfl <;> simp at hdrop ⊢ <;> omega
      · right; refine ⟨c, r, Sum.inl (c, .waitV), List.mem_cons_self, hleg, rfl, hok', ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; simp at hdrop ⊢; omega
      · left; refine ⟨Sum.inl (c, .redV), rfl, hokR, ?_⟩
        dsimp only [slotBudget, singletonSub1, s1] at hdrop ⊢; simp at hdrop ⊢; omega
    | normal =>
      rcases normal_like_dom_move H hwf c .normal (Or.inl rfl) hok o hp with
        ⟨hok', hdrop⟩ | ⟨r, hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inl (c, .normal), rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
      · right; exact ⟨c, r, Sum.inl (c, .normal), List.mem_cons_self, hleg, rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
    | redY =>
      rcases normal_like_dom_move H hwf c .redY (Or.inr (Or.inl rfl)) hok o hp with
        ⟨hok', hdrop⟩ | ⟨r, hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inl (c, .redY), rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
      · right; exact ⟨c, r, Sum.inl (c, .redY), List.mem_cons_self, hleg, rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
    | redV =>
      rcases normal_like_dom_move H hwf c .redV (Or.inr (Or.inr rfl)) hok o hp with
        ⟨hok', hdrop⟩ | ⟨r, hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inl (c, .redV), rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
      · right; exact ⟨c, r, Sum.inl (c, .redV), List.mem_cons_self, hleg, rfl, hok', by unfold slotBudget singletonSub1; simp; omega⟩
  | inr p =>
    obtain ⟨c1, c2, st1, st2⟩ := p
    have hne : c1 ≠ c2 := fun h => by subst h; exact (List.nodup_cons.mp hdj).1 List.mem_cons_self
    rcases List.mem_cons.mp hc with h | h
    · subst h; dsimp only [s1]
      rcases pair_dom_move_left H hwf c c2 hne st1 st2 hok o hp with
        ⟨st1', st2', hok', hdrop⟩ | ⟨rc, r, st1', st2', hrc, hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inr (c, c2, st1', st2'), rfl, hok', hdrop⟩
      · right; exact ⟨rc, r, Sum.inr (c, c2, st1', st2'), by rcases hrc with rfl|rfl <;> simp [slotCopies], hleg, rfl, hok', hdrop⟩
    · have hc2 : c = c2 := by simpa [slotCopies] using h
      subst hc2; dsimp only [s1]
      have hok_sw : OkPair s c c1 st2 st1 := by
        refine ⟨hok.2.1, hok.1, ?_⟩
        rcases hok.2.2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨b, a⟩
        · exact Or.inr (Or.inr ⟨b, a⟩)
        · exact Or.inr (Or.inl ⟨b, a⟩)
      have hpb_sw : ∀ (s0 : State (k * 11)) (a b : CopySt), pairBudget s0 c c1 b a = pairBudget s0 c1 c a b := by
        intro s0 a b; unfold pairBudget; rw [Bool.and_comm, Nat.add_comm]
      have hok_unsw : ∀ (s0 : State (k * 11)) (a b : CopySt), OkPair s0 c c1 b a → OkPair s0 c1 c a b := by
        intro s0 a b h0; refine ⟨h0.2.1, h0.1, ?_⟩
        rcases h0.2.2 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
        · exact Or.inl ⟨y, x⟩
        · exact Or.inr (Or.inr ⟨y, x⟩)
        · exact Or.inr (Or.inl ⟨y, x⟩)
      rcases pair_dom_move_left H hwf c c1 (Ne.symm hne) st2 st1 hok_sw o hp with
        ⟨st2', st1', hok', hdrop⟩ | ⟨rc, r, st2', st1', hrc, hleg, hok', hdrop⟩
      · left; exact ⟨Sum.inr (c1, c, st1', st2'), rfl, hok_unsw _ _ _ hok', by
          dsimp only [slotBudget]; rw [← hpb_sw s st1 st2, ← hpb_sw (play (XGraph H) s (pack c o)) st1' st2']; exact hdrop⟩
      · right; exact ⟨rc, r, Sum.inr (c1, c, st1', st2'), by rcases hrc with rfl|rfl <;> simp [slotCopies], hleg, rfl,
          hok_unsw _ _ _ hok', by dsimp only [slotBudget]; rw [← hpb_sw s st1 st2, ← hpb_sw _ st1' st2']; exact hdrop⟩

theorem slots_update_other {k : Nat} (H : Graph k) {s : State (k * 11)}
    {slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))}
    {c : Fin k} (hnot : c ∉ slots.flatMap slotCopies) (o : Fin 11) :
    (∀ sl ∈ slots, slotOk s sl → slotOk (play (XGraph H) s (pack c o)) sl) ∧
    totalBudget (play (XGraph H) s (pack c o)) slots = totalBudget s slots := by
  have hne : ∀ sl ∈ slots, ∀ c' ∈ slotCopies sl, c ≠ c' :=
    fun sl hsl c' hc' he => hnot (List.mem_flatMap.mpr ⟨sl, hsl, he ▸ hc'⟩)
  constructor
  · intro sl hsl hok
    cases sl with
    | inl p => exact okCopy_of_eq (counters_play_diff H s (hne _ hsl p.1 List.mem_cons_self) o) hok
    | inr p =>
      exact ⟨okCopy_of_eq (counters_play_diff H s (hne _ hsl p.1 List.mem_cons_self) o) hok.1,
             okCopy_of_eq (counters_play_diff H s (hne _ hsl p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)) o) hok.2.1,
             hok.2.2⟩
  · unfold totalBudget; congr 1; apply List.map_congr_left; intro sl hsl
    cases sl with
    | inl p => dsimp only [slotBudget]; rw [copyDef_of_eq (counters_play_diff H s (hne _ hsl p.1 List.mem_cons_self) o)]
    | inr p =>
      dsimp only [slotBudget, pairBudget]
      rw [copyDef_of_eq (counters_play_diff H s (hne _ hsl p.1 List.mem_cons_self) o),
          copyDef_of_eq (counters_play_diff H s (hne _ hsl p.2.1 (List.mem_cons_of_mem _ List.mem_cons_self)) o)]

theorem list_split_of_mem_flatMap {k : Nat}
    {slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))}
    {c : Fin k} (hc : c ∈ slots.flatMap slotCopies) :
    ∃ pref sl suff, slots = pref ++ sl :: suff ∧ c ∈ slotCopies sl := by
  induction slots with
  | nil => cases hc
  | cons a as ih =>
    simp only [List.flatMap_cons, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact ⟨[], a, as, rfl, h1⟩
    · obtain ⟨pref, sl, suff, heq, hm⟩ := ih h2
      exact ⟨a :: pref, sl, suff, by simp [heq], hm⟩

theorem slots_stallerForces {k : Nat} (H : Graph k) :
    ∀ (m : Nat) {s : State (k * 11)}
      (slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))),
      NonRootwf H s →
      (slots.flatMap slotCopies).Nodup →
      (∀ sl ∈ slots, slotOk s sl) →
      (∀ c : Fin k, c ∈ slots.flatMap slotCopies) →
      m ≤ totalBudget s slots →
      StallerForces (XGraph H) s true m := by
  suffices hstrong : ∀ (n m : Nat) {s : State (k * 11)}
      (slots : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))),
      m ≤ n →
      NonRootwf H s →
      (slots.flatMap slotCopies).Nodup →
      (∀ sl ∈ slots, slotOk s sl) →
      (∀ c : Fin k, c ∈ slots.flatMap slotCopies) →
      m ≤ totalBudget s slots →
      StallerForces (XGraph H) s true m from
    fun m s slots => hstrong m m slots (Nat.le_refl m)
  intro n
  induction n with
  | zero =>
    intro m s _ hm _ _ _ _ _
    have : m = 0 := by omega
    subst this; exact StallerForces.zero s true
  | succ n' ih =>
    intro m
    match m with
    | 0 => intro s _ _ _ _ _ _ _; exact StallerForces.zero s true
    | 1 =>
      intro s slots _ hwf hnd hok hcov hle
      obtain ⟨u0, _, hleg0, _, _, _, _⟩ := exists_move_from_slots H hwf slots hnd hok (by omega)
      exact StallerForces.dom ⟨u0, hleg0⟩ (fun _ _ => StallerForces.zero _ _)
    | m'' + 2 =>
      intro s slots hm hwf hnd hok hcov hle
      obtain ⟨u0, _, hleg0, _, _, _, _⟩ := exists_move_from_slots H hwf slots hnd hok (by omega)
      refine StallerForces.dom ⟨u0, hleg0⟩ ?_
      intro v hv
      have hvp : s.played v = false := ((isLegal_iff _ _ _).mp hv).1
      let c : Fin k := ⟨v.val / 11, div_lt_k v⟩
      let o : Fin 11 := ⟨v.val % 11, Nat.mod_lt _ (by omega)⟩
      have hveq : pack c o = v := pack_div_mod v
      rw [← hveq] at hvp ⊢
      let s1 := play (XGraph H) s (pack c o)
      have hwf1 := nonRootwf_play H hwf (pack c o)
      obtain ⟨pref, sl, suff, hsplit, hc_sl⟩ := list_split_of_mem_flatMap (hcov c)
      have hnd_sp : (pref.flatMap slotCopies ++ (slotCopies sl ++ suff.flatMap slotCopies)).Nodup := by
        rw [hsplit] at hnd; simpa [List.flatMap_append, List.flatMap_cons] using hnd
      have ⟨hnd_pref, hnd_slsuff, hdj_p_rest⟩ := List.nodup_append.mp hnd_sp
      have ⟨hnd_sl, hnd_suff, hdj_sl_suff⟩ := List.nodup_append.mp hnd_slsuff
      have hnot_pref : ∀ x ∈ slotCopies sl, x ∉ pref.flatMap slotCopies :=
        fun x hx hxp => hdj_p_rest x hxp x (List.mem_append_left _ hx) rfl
      have hnot_suff : ∀ x ∈ slotCopies sl, x ∉ suff.flatMap slotCopies :=
        fun x hx hxs => hdj_sl_suff x hx x hxs rfl
      have hok_sl : slotOk s sl := hok sl (by rw [hsplit]; simp)
      have hok_pref : ∀ x ∈ pref, slotOk s x := fun x hx => hok x (by rw [hsplit]; simp [hx])
      have hok_suff : ∀ x ∈ suff, slotOk s x := fun x hx => hok x (by rw [hsplit]; simp [hx])
      have hupd_ps : ∀ (s0 : State (k * 11)) (xc : Fin k) (xo : Fin 11),
          xc ∈ slotCopies sl →
          (∀ x ∈ pref, slotOk s0 x) → (∀ x ∈ suff, slotOk s0 x) →
          (∀ x ∈ pref, slotOk (play (XGraph H) s0 (pack xc xo)) x) ∧
          (∀ x ∈ suff, slotOk (play (XGraph H) s0 (pack xc xo)) x) ∧
          totalBudget (play (XGraph H) s0 (pack xc xo)) pref = totalBudget s0 pref ∧
          totalBudget (play (XGraph H) s0 (pack xc xo)) suff = totalBudget s0 suff := by
        intro s0 xc xo hxc hp0 hs0
        have ⟨hp1, htp⟩ := slots_update_other H (hnot_pref xc hxc) xo (s := s0)
        have ⟨hs1, hts⟩ := slots_update_other H (hnot_suff xc hxc) xo (s := s0)
        exact ⟨fun x hx => hp1 x hx (hp0 x hx), fun x hx => hs1 x hx (hs0 x hx), htp, hts⟩
      have ⟨hp1, hs1, htp1, hts1⟩ := hupd_ps s c o hc_sl hok_pref hok_suff
      have hbud_split : ∀ (s0 : State (k * 11)) (sl0 : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)),
          totalBudget s0 (pref ++ sl0 :: suff) = totalBudget s0 pref + slotBudget s0 sl0 + totalBudget s0 suff := by
        intro s0 sl0; unfold totalBudget; simp [List.map_append, List.sum_append]; omega
      have hflat_eq : ∀ (sl' : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)),
          slotCopies sl' = slotCopies sl →
          (pref ++ sl' :: suff).flatMap slotCopies = slots.flatMap slotCopies := by
        intro sl' hcf; rw [hsplit]; simp [List.flatMap_append, List.flatMap_cons, hcf]
      rcases dom_move_in_slot H hwf sl hnd_sl hok_sl c hc_sl o hvp with
        ⟨sl', hcf, hok_sl', hdrop⟩ | ⟨rc, r, sl', hrc, hleg_r, hcf, hok_sl', hdrop⟩
      · let slots1 := pref ++ sl' :: suff
        have hfl1 : slots1.flatMap slotCopies = slots.flatMap slotCopies := hflat_eq sl' hcf
        have hok1 : ∀ x ∈ slots1, slotOk s1 x := by
          intro x hx; simp only [slots1, List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact hp1 x hx
          · exact hok_sl'
          · exact hs1 x hx
        have hle1 : m'' + 1 ≤ totalBudget s1 slots1 := by
          rw [hsplit, hbud_split s sl] at hle
          rw [show slots1 = pref ++ sl' :: suff from rfl, hbud_split s1 sl', htp1, hts1]
          dsimp only [s1] at hdrop htp1 hts1 ⊢; omega
        obtain ⟨u, slots2, hleg_u, _, hfl2, hok2, hbud2⟩ :=
          exists_move_from_slots H hwf1 slots1 (by rw [hfl1]; exact hnd) hok1 (by dsimp only [s1] at hle1 ⊢; omega)
        exact StallerForces.stal u hleg_u
          (ih m'' slots2 (by omega) (nonRootwf_play H hwf1 u) (by rw [hfl2, hfl1]; exact hnd) hok2
            (fun x => by rw [hfl2, hfl1]; exact hcov x) (by dsimp only [s1] at hle1 hbud2 ⊢; omega))
      · let slots2 := pref ++ sl' :: suff
        have hfl2 : slots2.flatMap slotCopies = slots.flatMap slotCopies := hflat_eq sl' hcf
        have ⟨hp2, hs2, htp2, hts2⟩ := hupd_ps s1 rc r hrc hp1 hs1
        have hok2 : ∀ x ∈ slots2, slotOk (play (XGraph H) s1 (pack rc r)) x := by
          intro x hx; simp only [slots2, List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | hx
          · exact hp2 x hx
          · exact hok_sl'
          · exact hs2 x hx
        have hle2 : m'' ≤ totalBudget (play (XGraph H) s1 (pack rc r)) slots2 := by
          rw [hsplit, hbud_split s sl] at hle
          rw [show slots2 = pref ++ sl' :: suff from rfl, hbud_split _ sl', htp2, hts2, htp1, hts1]
          dsimp only [s1] at hdrop htp1 hts1 htp2 hts2 ⊢; omega
        exact StallerForces.stal (pack rc r) hleg_r
          (ih m'' slots2 (by omega) (nonRootwf_play H hwf1 (pack rc r)) (by rw [hfl2]; exact hnd) hok2
            (fun x => by rw [hfl2]; exact hcov x) (by dsimp only [s1] at hle2 ⊢; omega))

/-! ## Lower Bounds on `X(H)` -/

def freshPairsFrom {k : Nat} (start : Nat) : Nat → List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt))
  | 0 => []
  | q + 1 =>
    if h : start + 1 < k then
      Sum.inr (⟨start, by omega⟩, ⟨start + 1, h⟩, .fresh, .fresh) :: freshPairsFrom (start + 2) q
    else []

def freshSlots (k : Nat) : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)) :=
  if _h : k % 2 = 0 then freshPairsFrom 0 (k / 2)
  else if hk : 0 < k then Sum.inl (⟨0, hk⟩, .fresh) :: freshPairsFrom 1 (k / 2)
  else []

theorem freshPairsFrom_flatMap {k : Nat} (start q : Nat) (hbound : start + 2 * q ≤ k) :
    ((freshPairsFrom (k := k) start q).flatMap slotCopies).map Fin.val =
      List.range' start (2 * q) := by
  induction q generalizing start with
  | zero => simp [freshPairsFrom]
  | succ q' ih =>
    unfold freshPairsFrom
    rw [dite_eq_left (by omega)]
    simp only [List.flatMap_cons, slotCopies, List.map_append, List.map_cons, List.map_nil]
    rw [ih (start + 2) (by omega)]
    rw [show 2 * (q' + 1) = (2 * q' + 1) + 1 by omega, List.range'_succ,
        show 2 * q' + 1 = 2 * q' + 1 from rfl, List.range'_succ]
    simp [show start + 1 + 1 = start + 2 by omega]

theorem freshPairsFrom_len_budget {k : Nat} (A : VSet k) (start q : Nat) (hbound : start + 2 * q ≤ k) :
    totalBudget (initState (rootPre A)) (freshPairsFrom (k := k) start q) = 19 * q := by
  induction q generalizing start with
  | zero => simp [freshPairsFrom, totalBudget]
  | succ q' ih =>
    unfold freshPairsFrom
    rw [dite_eq_left (by omega)]
    have hdef : ∀ c : Fin k, copyDef (initState (rootPre A)) c .fresh = 10 := by
      intro c
      have h0 : ∀ x : Fin 11, (initState (rootPre A)).played (pack c x) = false := fun _ => rfl
      unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
      rw [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10]; simp
    unfold totalBudget; simp only [List.map_cons, List.sum_cons, slotBudget, pairBudget, isCleanSt, Bool.and_self, ↓reduceIte, hdef]
    have := ih (start + 2) (by omega); unfold totalBudget at this; omega

theorem freshSlots_props {k : Nat} (hk : 1 ≤ k) (A : VSet k) :
    let slots := freshSlots k
    (slots.flatMap slotCopies).Nodup ∧
    (∀ c : Fin k, c ∈ slots.flatMap slotCopies) ∧
    (∀ sl ∈ slots, slotOk (initState (rootPre A)) sl) ∧
    totalBudget (initState (rootPre A)) slots = (19 * k) / 2 := by
  have hval_nodup : ∀ {xs : List (Fin k)}, (xs.map Fin.val).Nodup → xs.Nodup := by
    intro xs h; induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      simp only [List.map_cons, List.nodup_cons] at h ⊢
      exact ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
  have hfresh : ∀ c : Fin k, OkCopy (initState (rootPre A)) c .fresh := fun _ _ => rfl
  have hok_pairs : ∀ (start q : Nat) (sl : (Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)),
      sl ∈ freshPairsFrom start q → slotOk (initState (rootPre A)) sl := by
    intro start q; induction q generalizing start with
    | zero => intro _ h; cases h
    | succ q' ih =>
      intro sl hsl; unfold freshPairsFrom at hsl
      split at hsl
      · cases List.mem_cons.mp hsl with
        | inl he => subst he; exact ⟨hfresh _, hfresh _, Or.inl ⟨rfl, rfl⟩⟩
        | inr hm => exact ih (start + 2) sl hm
      · cases hsl
  dsimp only
  unfold freshSlots
  by_cases hev : k % 2 = 0
  · rw [dite_eq_left hev]
    have hfm := freshPairsFrom_flatMap (k := k) 0 (k / 2) (by omega)
    refine ⟨hval_nodup (by rw [hfm]; exact List.nodup_range'), ?_, hok_pairs 0 (k / 2), ?_⟩
    · intro c
      have hm : c.val ∈ ((freshPairsFrom (k := k) 0 (k / 2)).flatMap slotCopies).map Fin.val := by
        rw [hfm]; exact List.mem_range'.mpr ⟨c.val, by have := c.isLt; omega, by omega⟩
      rcases List.mem_map.mp hm with ⟨c', hc', he⟩
      exact (Fin.ext he) ▸ hc'
    · rw [freshPairsFrom_len_budget A 0 (k / 2) (by omega)]; omega
  · rw [dite_eq_right hev, dite_eq_left (by omega)]
    have hfm := freshPairsFrom_flatMap (k := k) 1 (k / 2) (by omega)
    have hmap : ((Sum.inl (⟨0, by omega⟩, CopySt.fresh) :: freshPairsFrom (k := k) 1 (k / 2)).flatMap slotCopies).map Fin.val =
        List.range' 0 k := by
      simp only [List.flatMap_cons, slotCopies, List.map_append, List.map_cons, List.map_nil, hfm]
      rw [show k = (2 * (k / 2)) + 1 by omega, List.range'_succ]; simp; omega
    refine ⟨hval_nodup (by rw [hmap]; exact List.nodup_range'), ?_, ?_, ?_⟩
    · intro c
      have hm : c.val ∈ ((Sum.inl (⟨0, by omega⟩, CopySt.fresh) :: freshPairsFrom (k := k) 1 (k / 2)).flatMap slotCopies).map Fin.val := by
        rw [hmap]; exact List.mem_range'.mpr ⟨c.val, by have := c.isLt; omega, by omega⟩
      rcases List.mem_map.mp hm with ⟨c', hc', he⟩
      exact (Fin.ext he) ▸ hc'
    · intro sl hsl; cases List.mem_cons.mp hsl with
      | inl he => subst he; exact hfresh _
      | inr hm => exact hok_pairs 1 (k / 2) sl hm
    · unfold totalBudget; simp only [List.map_cons, List.sum_cons, slotBudget, singletonSub1, ↓reduceIte]
      have hdef0 : copyDef (initState (rootPre A)) ⟨0, by omega⟩ .fresh = 10 := by
        have h0 : ∀ x : Fin 11, (initState (rootPre A)).played (pack ⟨0, by omega⟩ x) = false := fun _ => rfl
        unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
        rw [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 8, h0 9, h0 10]; simp
      have hp := freshPairsFrom_len_budget A 1 (k / 2) (by omega)
      unfold totalBudget at hp; rw [hdef0, hp]; omega

theorem lower_gammaLg_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    (19 * k) / 2 ≤ gammaLgPre (XGraph H) (rootPre A) := by
  obtain ⟨hnd, hcov, hok, hbud⟩ := freshSlots_props hk A
  have hsf := slots_stallerForces H ((19 * k) / 2) (freshSlots k) (nonRootwf_init H A) hnd hok hcov (by omega)
  exact StallerForces_le_gameVal hsf (by omega)

theorem lower_gammaLg'_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    (19 * k + 1) / 2 ≤ gammaLgPre' (XGraph H) (rootPre A) := by
  obtain ⟨hnd, hcov, hok, hbud⟩ := freshSlots_props hk A
  by_cases hev : k % 2 = 0
  · obtain ⟨u, slots', hleg, _, hfl, hok', hbud'⟩ :=
      exists_move_from_slots H (nonRootwf_init H A) (freshSlots k) hnd hok (by omega)
    have hsf := slots_stallerForces H ((19 * k) / 2 - 1) slots'
      (nonRootwf_play H (nonRootwf_init H A) u) (by rw [hfl]; exact hnd) hok'
      (fun c => by rw [hfl]; exact hcov c) (by omega)
    have hsf' : StallerForces (XGraph H) (initState (rootPre A)) false ((19 * k) / 2) := by
      have heq : ((19 * k) / 2 - 1) + 1 = (19 * k) / 2 := by omega
      rw [← heq]; exact StallerForces.stal u hleg hsf
    rw [show (19 * k + 1) / 2 = (19 * k) / 2 by omega]
    exact StallerForces_le_gameVal hsf' (by omega)
  · have hfs : freshSlots k = Sum.inl (⟨0, by omega⟩, .fresh) :: freshPairsFrom 1 (k / 2) := by
      unfold freshSlots; rw [dite_eq_right hev, dite_eq_left (by omega)]
    let c0 : Fin k := ⟨0, by omega⟩
    let s1 := play (XGraph H) (initState (rootPre A)) (pack c0 8)
    have hleg : isLegal (XGraph H) (initState (rootPre A)) (pack c0 8) = true :=
      isLegal_t H (nonRootwf_init H A) c0 rfl (Or.inl rfl)
    have hok1_0 : OkCopy s1 c0 .normal := by
      have ⟨hself, hoth⟩ := counters_play_same H (initState (rootPre A)) c0 8
      have h0 : ∀ x : Fin 11, (initState (rootPre A)).played (pack c0 x) = false := fun _ => rfl
      refine ⟨by unfold tDone; rw [hself]; rfl,
        fun _ => by unfold yBlk; rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide), hoth 5 (by decide), h0 0, h0 1, h0 3, h0 5]; simp [b2n],
        fun _ => by unfold vBlk; rw [hoth 7 (by decide), hoth 9 (by decide), h0 7, h0 9]; simp [b2n]⟩
    have hdef1_0 : copyDef s1 c0 .normal = 9 := by
      have ⟨hself, hoth⟩ := counters_play_same H (initState (rootPre A)) c0 8
      have h0 : ∀ x : Fin 11, (initState (rootPre A)).played (pack c0 x) = false := fun _ => rfl
      unfold copyDef yDef rDone tDone vDone yDone sDone b2n yNeed vNeed
      rw [hself, hoth 0 (by decide), hoth 1 (by decide), hoth 2 (by decide), hoth 3 (by decide),
          hoth 4 (by decide), hoth 5 (by decide), hoth 6 (by decide), hoth 7 (by decide),
          hoth 9 (by decide), hoth 10 (by decide),
          h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, h0 6, h0 7, h0 9, h0 10]; simp
    let slots' : List ((Fin k × CopySt) ⊕ (Fin k × Fin k × CopySt × CopySt)) :=
      Sum.inl (c0, .normal) :: freshPairsFrom 1 (k / 2)
    have hfl : slots'.flatMap slotCopies = (freshSlots k).flatMap slotCopies := by
      rw [hfs]; rfl
    have hnot : c0 ∉ (freshPairsFrom (k := k) 1 (k / 2)).flatMap slotCopies := by
      intro hm
      have hv := List.mem_map_of_mem (f := Fin.val) hm
      rw [freshPairsFrom_flatMap 1 (k / 2) (by omega), List.mem_range'] at hv
      obtain ⟨j, hj, hje⟩ := hv; simp only [c0] at hje; omega
    have ⟨hup_ok, hup_bud⟩ := slots_update_other H hnot 8 (s := initState (rootPre A))
    have hok' : ∀ sl ∈ slots', slotOk s1 sl := by
      intro sl hsl; cases List.mem_cons.mp hsl with
      | inl he => subst he; exact hok1_0
      | inr hm => exact hup_ok sl hm (hok sl (by rw [hfs]; exact List.mem_cons_of_mem _ hm))
    have hbud' : totalBudget s1 slots' = 9 + 19 * (k / 2) := by
      change (slots'.map (slotBudget s1)).sum = 9 + 19 * (k / 2)
      dsimp only [slots']
      simp only [List.map_cons, List.sum_cons, slotBudget, singletonSub1, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, hdef1_0]
      have : ((freshPairsFrom (k := k) 1 (k / 2)).map (slotBudget s1)).sum =
          totalBudget (initState (rootPre A)) (freshPairsFrom (k := k) 1 (k / 2)) := hup_bud
      rw [this, freshPairsFrom_len_budget A 1 (k / 2) (by omega)]
    have hsf := slots_stallerForces H (9 + 19 * (k / 2)) slots'
      (nonRootwf_play H (nonRootwf_init H A) (pack c0 8))
      (by rw [hfl]; exact hnd) hok' (fun c => by rw [hfl]; exact hcov c) (by dsimp only [s1] at hbud'; omega)
    have hsf' : StallerForces (XGraph H) (initState (rootPre A)) false ((19 * k + 1) / 2) := by
      rw [show (19 * k + 1) / 2 = (9 + 19 * (k / 2)) + 1 by omega]
      exact StallerForces.stal (pack c0 8) hleg hsf
    exact StallerForces_le_gameVal hsf' (by omega)

/-! ## Upper Bounds on `X(H)` (3-Phase Dominator Strategy) -/

def isRootV {k : Nat} (a : Fin (k * 11)) : Bool := a.val % 11 == 0
def isPoolLeaf {k : Nat} (a : Fin (k * 11)) : Bool :=
  a.val % 11 == 2 || a.val % 11 == 4 || a.val % 11 == 6 || a.val % 11 == 8

def playedRoots {k : Nat} (s : State (k * 11)) : Nat :=
  countSet (fun a => isRootV a && s.played a)
def playedPool {k : Nat} (s : State (k * 11)) : Nat :=
  countSet (fun a => isPoolLeaf a && s.played a)
def forbPool {k : Nat} (H : Graph k) (s : State (k * 11)) : Nat :=
  countSet (fun a => isPoolLeaf a && !s.played a && isForb (XGraph H) s a)

theorem countSet_root_le_k {k : Nat} (s : State (k * 11)) : playedRoots s ≤ k := by
  have hle : playedRoots s ≤ countSet (isRootV (k := k)) :=
    countSet_mono (fun a ha => (Bool.and_eq_true _ _ |>.mp ha).1)
  have htot : countSet (isRootV (k := k)) = k := by
    unfold countSet
    have haux : ∀ m : Nat, ((List.range (m * 11)).filter fun i => i % 11 == 0).length = m := by
      intro m; induction m with
      | zero => simp
      | succ m' ih =>
        rw [Nat.add_mul, Nat.one_mul, List.range_add, List.filter_append, List.length_append, ih]
        have : ((List.range 11).filter fun x => (m' * 11 + x) % 11 == 0).length = 1 := by
          have hmod : ∀ x, (m' * 11 + x) % 11 = x % 11 := fun x => by
            rw [Nat.mul_comm m' 11, Nat.mul_add_mod]
          simp only [hmod]; decide
        have hmap : (List.map (m' * 11 + ·) (List.range 11)).filter (fun i => i % 11 == 0) =
            List.map (m' * 11 + ·) ((List.range 11).filter fun x => (m' * 11 + x) % 11 == 0) :=
          List.filter_map
        rw [hmap, List.length_map, this]
    have hmap : ((List.finRange (k * 11)).filter isRootV).length =
        ((List.range (k * 11)).filter fun i => i % 11 == 0).length := by
      have : (List.finRange (k * 11)).map Fin.val = List.range (k * 11) := by
        apply List.ext_getElem; simp; intro i h1 h2; simp
      rw [← this, List.filter_map, List.length_map]; rfl
    rw [hmap, haux k]
  omega

theorem countSet_pool_eq_4k (k : Nat) : countSet (isPoolLeaf (k := k)) = 4 * k := by
  unfold countSet
  have haux : ∀ m : Nat,
      ((List.range (m * 11)).filter fun i => i % 11 == 2 || i % 11 == 4 || i % 11 == 6 || i % 11 == 8).length = 4 * m := by
    intro m; induction m with
    | zero => simp
    | succ m' ih =>
      rw [Nat.add_mul, Nat.one_mul, List.range_add, List.filter_append, List.length_append, ih]
      have hblk : ((List.range 11).filter fun x =>
          (m' * 11 + x) % 11 == 2 || (m' * 11 + x) % 11 == 4 || (m' * 11 + x) % 11 == 6 || (m' * 11 + x) % 11 == 8).length = 4 := by
        have hmod : ∀ x, (m' * 11 + x) % 11 = x % 11 := fun x => by
          rw [Nat.mul_comm m' 11, Nat.mul_add_mod]
        simp only [hmod]; decide
      have hmap : (List.map (m' * 11 + ·) (List.range 11)).filter
          (fun i => i % 11 == 2 || i % 11 == 4 || i % 11 == 6 || i % 11 == 8) =
          List.map (m' * 11 + ·) ((List.range 11).filter fun x =>
            (m' * 11 + x) % 11 == 2 || (m' * 11 + x) % 11 == 4 || (m' * 11 + x) % 11 == 6 || (m' * 11 + x) % 11 == 8) :=
        List.filter_map
      rw [hmap, List.length_map, hblk]; omega
  have hmap : ((List.finRange (k * 11)).filter isPoolLeaf).length =
      ((List.range (k * 11)).filter fun i => i % 11 == 2 || i % 11 == 4 || i % 11 == 6 || i % 11 == 8).length := by
    have : (List.finRange (k * 11)).map Fin.val = List.range (k * 11) := by
      apply List.ext_getElem; simp; intro i h1 h2; simp
    rw [← this, List.filter_map, List.length_map]; rfl
  rw [hmap, haux k]

theorem playedPool_add_forbPool_eq {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hnopool : ∀ a : Fin (k * 11), isPoolLeaf a = true → isLegal (XGraph H) s a = false) :
    playedPool s + forbPool H s = 4 * k := by
  have hpart : ∀ xs : List (Fin (k * 11)),
      (xs.filter fun a => isPoolLeaf a && s.played a).length +
      (xs.filter fun a => isPoolLeaf a && !s.played a && isForb (XGraph H) s a).length =
      (xs.filter isPoolLeaf).length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons]
      cases hl : isPoolLeaf a with
      | false => simp; exact ih
      | true =>
        cases hp : s.played a with
        | true => simp; omega
        | false =>
          have hnl := hnopool a hl
          have hf : isForb (XGraph H) s a = true := by
            unfold isLegal at hnl; cases h : isForb (XGraph H) s a <;> simp [h] at hnl ⊢
          simp [hf]; omega
  have h := hpart (List.finRange (k * 11))
  change playedPool s + forbPool H s = countSet (isPoolLeaf (k := k)) at h
  rw [h]; exact countSet_pool_eq_4k k

theorem forbPool_le_unplayed {k : Nat} (H : Graph k) (s : State (k * 11)) :
    forbPool H s ≤ unplayedCount s :=
  countSet_mono (fun _ ha => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ha).1).2)

theorem forbPool_mono_play_nonpool {k : Nat} (H : Graph k) {s : State (k * 11)} {v : Fin (k * 11)}
    (hnp : isPoolLeaf v = false) :
    forbPool H s ≤ forbPool H (play (XGraph H) s v) := by
  apply countSet_mono; intro a ha
  have h1 := Bool.and_eq_true _ _ |>.mp ha
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  have hne : a ≠ v := fun he => by subst he; rw [hnp] at h2; cases h2.1
  exact Bool.and_eq_true _ _ |>.mpr
    ⟨Bool.and_eq_true _ _ |>.mpr ⟨h2.1, by rw [play_played_other _ _ hne]; exact h2.2⟩,
     isForb_mono_play (XGraph H) s v a h1.2⟩

theorem forbPool_eq_play_of_nopool {k : Nat} (H : Graph k) {s : State (k * 11)}
    (hnopool : ∀ a : Fin (k * 11), isPoolLeaf a = true → isLegal (XGraph H) s a = false)
    (v : Fin (k * 11)) (hv : isLegal (XGraph H) s v = true) :
    forbPool H (play (XGraph H) s v) = forbPool H s := by
  have hnp : isPoolLeaf v = false := by
    cases h : isPoolLeaf v; rfl; rw [hnopool v h] at hv; cases hv
  have hsub : ∀ a : Fin (k * 11),
      (isPoolLeaf a && !(play (XGraph H) s v).played a && isForb (XGraph H) (play (XGraph H) s v) a) = true ↔
      (isPoolLeaf a && !s.played a && isForb (XGraph H) s a) = true := by
    intro a; constructor
    · intro ha
      have h1 := Bool.and_eq_true _ _ |>.mp ha
      have h2 := Bool.and_eq_true _ _ |>.mp h1.1
      have hne : a ≠ v := fun he => by subst he; rw [hnp] at h2; cases h2.1
      have hpa : s.played a = false := by
        rw [play_played_other _ _ hne] at h2; simpa using h2.2
      have hfa : isForb (XGraph H) s a = true := by
        have := hnopool a h2.1; unfold isLegal at this
        cases hf : isForb (XGraph H) s a <;> simp [hf] at this ⊢
      simp [h2.1, hpa, hfa]
    · intro ha
      have h1 := Bool.and_eq_true _ _ |>.mp ha
      have h2 := Bool.and_eq_true _ _ |>.mp h1.1
      have hne : a ≠ v := fun he => by subst he; rw [hnp] at h2; cases h2.1
      simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play (XGraph H) s v a h1.2]
  unfold forbPool countSet
  congr 1; apply List.filter_congr; intro a _
  exact Bool.eq_iff_iff.mpr (hsub a)

theorem phase3_domLimits {k : Nat} (H : Graph k) (p0 : Nat) :
    ∀ (u : Nat) {s : State (k * 11)} (turn : Bool),
      unplayedCount s = u →
      (∀ a : Fin (k * 11), isPoolLeaf a = true → isLegal (XGraph H) s a = false) →
      forbPool H s ≥ (3 * k - p0 + 1) / 2 →
      p0 ≤ 1 →
      ∃ M, DomLimits (XGraph H) s turn M ∧ countSet s.played + M ≤ (19 * k + p0) / 2 := by
  intro u
  induction u with
  | zero =>
    intro s turn hu _ hd hp0
    refine ⟨0, DomLimits.term (fun v => ?_), ?_⟩
    · cases hv : isLegal (XGraph H) s v with
      | false => rfl
      | true =>
        have hvp := ((isLegal_iff _ _ _).mp hv).1
        have := unplayedCount_play_lt (G := XGraph H) hvp; omega
    · have := forbPool_le_unplayed H s
      have := countSet_add_unplayedCount s; omega
  | succ u' ih =>
    intro s turn hu hnopool hd hp0
    have hstep : ∀ v : Fin (k * 11), isLegal (XGraph H) s v = true →
        ∃ M', DomLimits (XGraph H) (play (XGraph H) s v) (!turn) M' ∧
          countSet (play (XGraph H) s v).played + M' ≤ (19 * k + p0) / 2 := by
      intro v hv
      have hvp := ((isLegal_iff _ _ _).mp hv).1
      have hnp' : ∀ a, isPoolLeaf a = true → isLegal (XGraph H) (play (XGraph H) s v) a = false := by
        intro a ha; have h := hnopool a ha
        unfold isLegal at h ⊢
        have hf : isForb (XGraph H) s a = true := by cases h0 : isForb (XGraph H) s a <;> simp [h0] at h ⊢
        simp [isForb_mono_play (XGraph H) s v a hf]
      have hfeq := forbPool_eq_play_of_nopool H hnopool v hv
      have huc := unplayedCount_play_lt (G := XGraph H) hvp
      exact ih (!turn) (by omega) hnp' (by omega) hp0
    by_cases hex : ∃ v : Fin (k * 11), isLegal (XGraph H) s v = true
    · obtain ⟨v0, hv0⟩ := hex
      have hvp0 := ((isLegal_iff _ _ _).mp hv0).1
      have hcs0 := countSet_play_eq_succ (G := XGraph H) hvp0
      cases turn with
      | true =>
        obtain ⟨M', hdl', hb'⟩ := hstep v0 hv0
        exact ⟨M' + 1, DomLimits.dom v0 hv0 hdl', by omega⟩
      | false =>
        obtain ⟨M0, _, hb0⟩ := hstep v0 hv0
        have hlt : countSet s.played + 1 ≤ (19 * k + p0) / 2 := by omega
        let M := (19 * k + p0) / 2 - (countSet s.played + 1)
        refine ⟨M + 1, DomLimits.stal (fun v hv => ?_), by omega⟩
        obtain ⟨Mv, hdlv, hbv⟩ := hstep v hv
        have hcsv := countSet_play_eq_succ (G := XGraph H) ((isLegal_iff _ _ _).mp hv).1
        exact DomLimits.mono (by omega) hdlv
    · refine ⟨0, DomLimits.term (fun v => ?_), ?_⟩
      · cases hv : isLegal (XGraph H) s v; rfl; exact absurd ⟨v, hv⟩ hex
      · have := forbPool_le_unplayed H s
        have := countSet_add_unplayedCount s; omega

theorem dom_upper_aux {k : Nat} (H : Graph k) (p0 : Nat) (hp0 : p0 ≤ 1) :
    ∀ (u : Nat) {s : State (k * 11)} (turn : Bool) (l : Nat),
      unplayedCount s = u →
      WellFormed (XGraph H) s →
      l ≤ forbPool H s →
      playedPool s + (if turn then 0 else 1) ≤ playedRoots s + l + p0 →
      ∃ M, DomLimits (XGraph H) s turn M ∧ countSet s.played + M ≤ (19 * k + p0) / 2 := by
  have hst_bound : ∀ {s : State (k * 11)} (v : Fin (k * 11)), isLegal (XGraph H) s v = true →
      playedRoots s ≤ playedRoots (play (XGraph H) s v) ∧
      playedPool (play (XGraph H) s v) ≤ playedPool s + 1 ∧
      forbPool H s ≤ forbPool H (play (XGraph H) s v) := by
    intro s v hv
    have hr : playedRoots s ≤ playedRoots (play (XGraph H) s v) :=
      countSet_mono (fun a ha => by
        have h := Bool.and_eq_true _ _ |>.mp ha
        exact Bool.and_eq_true _ _ |>.mpr ⟨h.1, play_played_mono _ _ _ _ h.2⟩)
    have hpp : playedPool (play (XGraph H) s v) ≤ playedPool s + 1 := by
      have hvp := ((isLegal_iff _ _ _).mp hv).1
      have haux : ∀ xs : List (Fin (k * 11)), xs.Nodup →
          (xs.filter fun a => isPoolLeaf a && (play (XGraph H) s v).played a).length ≤
          (xs.filter fun a => isPoolLeaf a && s.played a).length + 1 := by
        intro xs hnd; induction xs with
        | nil => simp
        | cons a as ih =>
          have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases he : a = v
          · subst he
            have hfilt : as.filter (fun x => isPoolLeaf x && (play (XGraph H) s a).played x) =
                as.filter (fun x => isPoolLeaf x && s.played x) := by
              apply List.filter_congr; intro x hx
              rw [play_played_other _ _ (fun h => by rw [h] at hx; exact ha hx)]
            rw [hfilt]; cases isPoolLeaf a <;> cases s.played a <;> simp [play_played_self]
          · rw [play_played_other _ _ he]
            have := ih hnd'
            cases isPoolLeaf a <;> cases s.played a <;> simp <;> omega
      exact haux (List.finRange (k * 11)) (List.nodup_finRange _)
    have hfp : forbPool H s ≤ forbPool H (play (XGraph H) s v) := by
      apply countSet_mono; intro a ha
      -- Wait: if Staller plays a pool leaf `v`, `v` wasn't forbidden! So `v ≠ a`!
      have h1 := Bool.and_eq_true _ _ |>.mp ha
      have h2 := Bool.and_eq_true _ _ |>.mp h1.1
      have hne : a ≠ v := fun he => by subst he; unfold isLegal at hv; simp [h1.2] at hv
      exact Bool.and_eq_true _ _ |>.mpr
        ⟨Bool.and_eq_true _ _ |>.mpr ⟨h2.1, by rw [play_played_other _ _ hne]; exact h2.2⟩,
         isForb_mono_play (XGraph H) s v a h1.2⟩
    exact ⟨hr, hpp, hfp⟩
  intro u
  induction u with
  | zero =>
    intro s turn l hu hwf hl hinv
    have hterm : ∀ v : Fin (k * 11), isLegal (XGraph H) s v = false := by
      intro v; cases hv : isLegal (XGraph H) s v; rfl
      have := unplayedCount_play_lt (G := XGraph H) ((isLegal_iff _ _ _).mp hv).1; omega
    have hpart := playedPool_add_forbPool_eq H (fun a _ => hterm a)
    have hrc := countSet_root_le_k s
    have hfp_le := forbPool_le_unplayed H s
    have hcs := countSet_add_unplayedCount s
    exact ⟨0, DomLimits.term hterm, by omega⟩
  | succ u' ih =>
    intro s turn l hu hwf hl hinv
    cases turn with
    | false =>
      by_cases hex : ∃ v : Fin (k * 11), isLegal (XGraph H) s v = true
      · have hstep : ∀ v : Fin (k * 11), isLegal (XGraph H) s v = true →
            ∃ M', DomLimits (XGraph H) (play (XGraph H) s v) true M' ∧
              countSet (play (XGraph H) s v).played + M' ≤ (19 * k + p0) / 2 := by
          intro v hv
          have ⟨hr, hpp, hfp⟩ := hst_bound v hv
          have huc := unplayedCount_play_lt (G := XGraph H) ((isLegal_iff _ _ _).mp hv).1
          exact ih true l (by omega) (wellFormed_play hwf v) (by omega) (by simp at hinv ⊢; omega)
        obtain ⟨v0, hv0⟩ := hex
        obtain ⟨M0, _, hb0⟩ := hstep v0 hv0
        have hcs0 := countSet_play_eq_succ (G := XGraph H) ((isLegal_iff _ _ _).mp hv0).1
        let M := (19 * k + p0) / 2 - (countSet s.played + 1)
        refine ⟨M + 1, DomLimits.stal (fun v hv => ?_), by omega⟩
        obtain ⟨Mv, hdlv, hbv⟩ := hstep v hv
        have hcsv := countSet_play_eq_succ (G := XGraph H) ((isLegal_iff _ _ _).mp hv).1
        exact DomLimits.mono (by omega) hdlv
      · have hterm : ∀ v : Fin (k * 11), isLegal (XGraph H) s v = false := by
          intro v; cases hv : isLegal (XGraph H) s v; rfl; exact absurd ⟨v, hv⟩ hex
        have hpart := playedPool_add_forbPool_eq H (fun a _ => hterm a)
        have hrc := countSet_root_le_k s
        have hfp_le := forbPool_le_unplayed H s
        have hcs := countSet_add_unplayedCount s
        exact ⟨0, DomLimits.term hterm, by omega⟩
    | true =>
      by_cases hrt : ∃ r : Fin (k * 11), isRootV r = true ∧ isLegal (XGraph H) s r = true
      · -- Phase 1: Dominator plays a legal root `r`!
        obtain ⟨r, hr_root, hr_leg⟩ := hrt
        have hr_unp := ((isLegal_iff _ _ _).mp hr_leg).1
        have hr_not_pool : isPoolLeaf r = false := by
          unfold isRootV at hr_root; unfold isPoolLeaf
          have h0 : r.val % 11 = 0 := beq_iff_eq.mp hr_root
          simp [h0]
        have hr_inc : playedRoots s + 1 ≤ playedRoots (play (XGraph H) s r) :=
          countSet_strict_mono (fun a ha => by
            have h := Bool.and_eq_true _ _ |>.mp ha
            exact Bool.and_eq_true _ _ |>.mpr ⟨h.1, play_played_mono _ _ _ _ h.2⟩)
            (by rw [hr_root, hr_unp]; rfl) (by rw [hr_root, play_played_self]; rfl)
        have hpp_eq : playedPool (play (XGraph H) s r) = playedPool s := by
          unfold playedPool countSet; congr 1; apply List.filter_congr; intro a _
          by_cases he : a = r
          · subst he; simp [hr_not_pool]
          · rw [play_played_other _ _ he]
        have hfp_mono := forbPool_mono_play_nonpool H hr_not_pool (s := s)
        have huc := unplayedCount_play_lt (G := XGraph H) hr_unp
        have hcs := countSet_play_eq_succ (G := XGraph H) hr_unp
        obtain ⟨M', hdl', hb'⟩ := ih false l (by omega) (wellFormed_play hwf r) (by omega) (by simp at hinv ⊢; omega)
        exact ⟨M' + 1, DomLimits.dom r hr_leg hdl', by omega⟩
      · by_cases hpl : ∃ lp : Fin (k * 11), isPoolLeaf lp = true ∧ isLegal (XGraph H) s lp = true
        · -- Phase 2: no root is legal, so every support `{1,3,5,7}` is marked; play `lp - 1`!
          obtain ⟨lp, hlp_pool, hlp_leg⟩ := hpl
          let c : Fin k := ⟨lp.val / 11, div_lt_k lp⟩
          let ol : Fin 11 := ⟨lp.val % 11, Nat.mod_lt _ (by omega)⟩
          have hol_mem : ol.val = 2 ∨ ol.val = 4 ∨ ol.val = 6 ∨ ol.val = 8 := by
            unfold isPoolLeaf at hlp_pool; dsimp [ol]
            rcases Bool.or_eq_true _ _ |>.mp hlp_pool with h1 | h8
            · rcases Bool.or_eq_true _ _ |>.mp h1 with h2 | h6
              · rcases Bool.or_eq_true _ _ |>.mp h2 with h2' | h4
                · exact Or.inl (beq_iff_eq.mp h2')
                · exact Or.inr (Or.inl (beq_iff_eq.mp h4))
              · exact Or.inr (Or.inr (Or.inl (beq_iff_eq.mp h6)))
            · exact Or.inr (Or.inr (Or.inr (beq_iff_eq.mp h8)))
          let ow : Fin 11 := ⟨ol.val - 1, by omega⟩
          let w : Fin (k * 11) := pack c ow
          have hlp_eq : pack c ol = lp := pack_div_mod lp
          have hroot_forb : isForb (XGraph H) s (pack c 0) = true := by
            cases h : isForb (XGraph H) s (pack c 0)
            · exfalso; apply hrt
              refine ⟨pack c 0, by unfold isRootV; rw [pack_mod]; rfl, by unfold isLegal; simp [h]⟩
            · rfl
          have hw_marked : s.marked w = true := by
            unfold isForb at hroot_forb
            have hadj_rw : (XGraph H).adj (pack c 0) w = true := by
              rw [XGraph_adj_same]; rcases hol_mem with h|h|h|h <;> simp [ow, h, adjBlock]
            rcases Bool.or_eq_true _ _ |>.mp hroot_forb with hp | hm
            · exact hwf (pack c 0) w hp hadj_rw
            · have := List.all_eq_true.mp hm w (List.mem_finRange w)
              have hc : closedNbr (XGraph H) (pack c 0) w = true := by unfold closedNbr; simp [hadj_rw]
              simp [hc] at this; exact this
          have hlp_unp_mark : s.played lp = false ∧ s.marked lp = false := by
            obtain ⟨hlp_unp, u, hc, hum⟩ := (isLegal_iff _ _ _).mp hlp_leg
            refine ⟨hlp_unp, ?_⟩
            by_cases he : u = lp
            · subst he; exact hum
            · have huw : u = w := by
                unfold closedNbr at hc
                have hb : (u == lp) = false := by cases hh : (u == lp); rfl; exact absurd (beq_iff_eq.mp hh) he
                simp [hb] at hc
                rw [← pack_div_mod u, ← hlp_eq] at hc
                by_cases hcd : (⟨u.val / 11, div_lt_k u⟩ : Fin k) = c
                · rw [hcd, XGraph_adj_same] at hc
                  have huo : (⟨u.val % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ow := by
                    have huniq : ∀ (b a : Fin 11), (b.val = 2 ∨ b.val = 4 ∨ b.val = 6 ∨ b.val = 8) →
                        adjBlock b.val a.val = true → a.val = b.val - 1 := by decide
                    exact Fin.ext (huniq ol _ hol_mem hc)
                  rw [← pack_div_mod u, hcd, huo]
                · rw [XGraph_adj_diff H (Ne.symm hcd)] at hc
                  have hne0 : (ol.val == 0) = false := by rcases hol_mem with h|h|h|h <;> simp [h]
                  simp [hne0] at hc
              subst huw; rw [hw_marked] at hum; cases hum
          have hadj_wl : (XGraph H).adj w lp = true := by
            rw [← hlp_eq, XGraph_adj_same]; rcases hol_mem with h|h|h|h <;> simp [ow, h, adjBlock]
          have hw_unp : s.played w = false := by
            cases hwp : s.played w
            · rfl
            · have := hwf w lp hwp hadj_wl; rw [hlp_unp_mark.2] at this; cases this
          have hw_leg : isLegal (XGraph H) s w = true :=
            (isLegal_iff _ _ _).mpr ⟨hw_unp, lp, by unfold closedNbr; simp [hadj_wl], hlp_unp_mark.2⟩
          have hw_not_pool : isPoolLeaf w = false := by
            unfold isPoolLeaf; rw [pack_mod]; rcases hol_mem with h|h|h|h <;> simp [ow, h]
          have hlp_forb_after : isForb (XGraph H) (play (XGraph H) s w) lp = true := by
            unfold isForb; apply Bool.or_eq_true _ _ |>.mpr; right
            rw [List.all_eq_true]; intro u _
            cases hc : closedNbr (XGraph H) lp u with
            | false => simp
            | true =>
              apply Bool.or_eq_true _ _ |>.mpr; right
              by_cases he : u = lp
              · subst he; exact play_marked_of_adj _ _ _ _ hadj_wl
              · have huw : u = w := by
                  unfold closedNbr at hc
                  have hb : (u == lp) = false := by cases hh : (u == lp); rfl; exact absurd (beq_iff_eq.mp hh) he
                  simp [hb] at hc
                  rw [← pack_div_mod u, ← hlp_eq] at hc
                  by_cases hcd : (⟨u.val / 11, div_lt_k u⟩ : Fin k) = c
                  · rw [hcd, XGraph_adj_same] at hc
                    have huniq : ∀ (b a : Fin 11), (b.val = 2 ∨ b.val = 4 ∨ b.val = 6 ∨ b.val = 8) →
                        adjBlock b.val a.val = true → a.val = b.val - 1 := by decide
                    have huo : (⟨u.val % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = ow := Fin.ext (huniq ol _ hol_mem hc)
                    rw [← pack_div_mod u, hcd, huo]
                  · rw [XGraph_adj_diff H (Ne.symm hcd)] at hc
                    have hne0 : (ol.val == 0) = false := by rcases hol_mem with h|h|h|h <;> simp [h]
                    simp [hne0] at hc
                subst huw; exact play_marked_mono _ _ _ _ hw_marked
          have hfp_inc : forbPool H s + 1 ≤ forbPool H (play (XGraph H) s w) := by
            have hne_lw : lp ≠ w := fun he => by rw [he, hw_not_pool] at hlp_pool; cases hlp_pool
            refine countSet_strict_mono (fun a ha => ?_) (w := lp) ?_ ?_
            · have h1 := Bool.and_eq_true _ _ |>.mp ha
              have h2 := Bool.and_eq_true _ _ |>.mp h1.1
              have hne : a ≠ w := fun he => by subst he; rw [hw_not_pool] at h2; cases h2.1
              simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play (XGraph H) s w a h1.2]
            · unfold isLegal at hlp_leg
              have hf : isForb (XGraph H) s lp = false := by cases h : isForb (XGraph H) s lp <;> simp [h] at hlp_leg ⊢
              simp [hf]
            · simp [hlp_pool, play_played_other _ _ hne_lw, hlp_unp_mark.1, hlp_forb_after]
          have hpp_eq : playedPool (play (XGraph H) s w) = playedPool s := by
            unfold playedPool countSet; congr 1; apply List.filter_congr; intro a _
            by_cases he : a = w; subst he; simp [hw_not_pool]; rw [play_played_other _ _ he]
          have hr_mono : playedRoots s ≤ playedRoots (play (XGraph H) s w) :=
            countSet_mono (fun a ha => by
              have h := Bool.and_eq_true _ _ |>.mp ha
              exact Bool.and_eq_true _ _ |>.mpr ⟨h.1, play_played_mono _ _ _ _ h.2⟩)
          have huc := unplayedCount_play_lt (G := XGraph H) hw_unp
          have hcs := countSet_play_eq_succ (G := XGraph H) hw_unp
          obtain ⟨M', hdl', hb'⟩ := ih false (l + 1) (by omega) (wellFormed_play hwf w) (by omega) (by simp at hinv ⊢; omega)
          exact ⟨M' + 1, DomLimits.dom w hw_leg hdl', by omega⟩
        · -- Phase 3: no pool leaf is legal!
          have hnopool : ∀ a : Fin (k * 11), isPoolLeaf a = true → isLegal (XGraph H) s a = false := by
            intro a ha; cases hl : isLegal (XGraph H) s a; rfl; exact absurd ⟨a, ha, hl⟩ hpl
          have hpart := playedPool_add_forbPool_eq H hnopool
          have hrc := countSet_root_le_k s
          exact phase3_domLimits H p0 (u' + 1) true hu hnopool (by simp at hinv; omega) hp0

theorem upper_gammaLg_XH {k : Nat} (H : Graph k) (A : VSet k) :
    gammaLgPre (XGraph H) (rootPre A) ≤ (19 * k) / 2 := by
  have hpp0 : playedPool (initState (rootPre A)) = 0 := by
    unfold playedPool countSet initState emptySet; simp
  obtain ⟨M, hdl, hb⟩ := dom_upper_aux H 0 (by omega) (unplayedCount (initState (rootPre A))) true 0
    rfl (wellFormed_init _ _) (by omega) (by simp [hpp0])
  have hcs0 : countSet (initState (rootPre A)).played = 0 := by
    unfold countSet initState emptySet; simp
  exact Nat.le_trans (gameVal_le_DomLimits hdl) (by omega)

theorem upper_gammaLg'_XH {k : Nat} (H : Graph k) (A : VSet k) :
    gammaLgPre' (XGraph H) (rootPre A) ≤ (19 * k + 1) / 2 := by
  have hpp0 : playedPool (initState (rootPre A)) = 0 := by
    unfold playedPool countSet initState emptySet; simp
  obtain ⟨M, hdl, hb⟩ := dom_upper_aux H 1 (by omega) (unplayedCount (initState (rootPre A))) false 0
    rfl (wellFormed_init _ _) (by omega) (by simp [hpp0])
  have hcs0 : countSet (initState (rootPre A)).played = 0 := by
    unfold countSet initState emptySet; simp
  exact Nat.le_trans (gameVal_le_DomLimits hdl) (by omega)

/-! ## Main Theorems and Disproof of Conjecture 6.7 -/

theorem exact_gammaLg_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    gammaLgPre (XGraph H) (rootPre A) = (19 * k) / 2 :=
  Nat.le_antisymm (upper_gammaLg_XH H A) (lower_gammaLg_XH hk H A)

theorem exact_gammaLg'_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    gammaLgPre' (XGraph H) (rootPre A) = (19 * k + 1) / 2 :=
  Nat.le_antisymm (upper_gammaLg'_XH H A) (lower_gammaLg'_XH hk H A)

theorem rootPre_empty {k : Nat} : rootPre (k := k) emptySet = emptySet := by
  funext a; unfold rootPre emptySet; simp

def K2 : Graph 2 where
  adj u v := u.val != v.val
  symm u v := by revert u v; decide
  loopless v := by revert v; decide

def Pgraph (n : Nat) : Graph n where
  adj u v := (u.val + 1 == v.val) || (v.val + 1 == u.val)
  symm u v := Bool.or_comm _ _
  loopless v := by simp

def edgeless (n : Nat) : Graph n where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

theorem Pgraph_edgeCount (m : Nat) (hm : 1 ≤ m) : edgeCount (Pgraph m) + 1 = m := by
  unfold edgeCount
  have haux : ∀ n : Nat,
      ((List.range n).map fun u =>
        ((List.range n).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length).sum = n - 1 := by
    intro n; induction n with
    | zero => simp
    | succ n' ih =>
      cases n' with
      | zero => simp
      | succ k =>
        rw [List.range_succ, List.map_append, List.sum_append]
        have hlast : ((List.range (k + 2)).filter fun v => (k + 1 < v) && ((k + 1 + 1 == v) || (v + 1 == k + 1))).length = 0 := by
          apply List.length_eq_zero_iff.mpr; apply List.filter_eq_nil_iff.mpr
          intro v hv; rw [List.mem_range] at hv
          simp [show ¬(k + 1 < v) by omega]
        have hprev : ((List.range (k + 1)).map fun u =>
            ((List.range (k + 2)).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length).sum =
            ((List.range (k + 1)).map fun u =>
              ((List.range (k + 1)).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length).sum + 1 := by
          have hrow : ∀ u ∈ List.range (k + 1),
              ((List.range (k + 2)).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length =
              ((List.range (k + 1)).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length +
              (if u = k then 1 else 0) := by
            intro u hu; rw [List.mem_range] at hu
            rw [List.range_succ, List.filter_append, List.length_append]
            by_cases he : u = k
            · subst he; simp
            · simp [he, show k + 1 + 1 ≠ u by omega]
          have hsum_eq : ∀ xs : List Nat, xs.Nodup → (k ∈ xs) →
              (xs.map fun u => if u = k then 1 else 0).sum = 1 := by
            intro xs hnd hk; induction xs with
            | nil => cases hk
            | cons a as iha =>
              have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
              simp only [List.map_cons, List.sum_cons]
              cases List.mem_cons.mp hk with
              | inl he =>
                subst he; simp only [↓reduceIte]
                have hz : (as.map fun u => if u = k then 1 else 0).sum = 0 := by
                  have : ∀ ys : List Nat, k ∉ ys → (ys.map fun u => if u = k then 1 else 0).sum = 0 := by
                    intro ys hny; induction ys with
                    | nil => rfl
                    | cons b bs ihb =>
                      have hne : b ≠ k := fun h => hny (h ▸ List.mem_cons_self)
                      simp [hne, ihb (fun hm => hny (List.mem_cons_of_mem b hm))]
                  exact this as ha
                rw [hz]
              | inr hm =>
                have hne : a ≠ k := fun h => ha (h ▸ hm)
                simp [hne, iha hnd' hm]
          have hmap_sum : ∀ (xs : List Nat) (f g : Nat → Nat),
              (∀ x ∈ xs, f x = g x + if x = k then 1 else 0) →
              (xs.map f).sum = (xs.map g).sum + (xs.map fun x => if x = k then 1 else 0).sum := by
            intro xs f g hfg; induction xs with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, hfg a List.mem_cons_self,
                iha (fun x hx => hfg x (List.mem_cons_of_mem a hx))]; omega
          rw [hmap_sum _ _ _ hrow, hsum_eq _ List.nodup_range (List.mem_range.mpr (by omega))]
        simp only [List.map_singleton, List.sum_singleton]
        rw [← List.range_succ, hlast, hprev, ih]; omega
  have h1 : ((List.finRange m).map fun u =>
      ((List.finRange m).filter fun v => (u.val < v.val) && (Pgraph m).adj u v).length).sum =
      ((List.range m).map fun u =>
        ((List.range m).filter fun v => (u < v) && ((u + 1 == v) || (v + 1 == u))).length).sum := by
    have hfr : List.range m = (List.finRange m).map Fin.val := by
      apply List.ext_getElem; simp; intro i h1 h2; simp
    rw [hfr, List.map_map]; congr 1; apply List.map_congr_left; intro u _
    dsimp only [Function.comp_def]; rw [List.filter_map, List.length_map]; rfl
  rw [h1, haux m]; omega

theorem Pgraph_connected {n : Nat} (u v : Fin n) : Reach (Pgraph n) u v := by
  have step_up : ∀ (d a b : Nat) (hb : b < n) (hab : a ≤ b), b - a = d → Reach (Pgraph n) ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨b, hb⟩ := by
    intro d; induction d with
    | zero =>
      intro a b hb hab hd
      have he : a = b := by omega
      subst he; exact Reach.refl _
    | succ d' ih =>
      intro a b hb hab hd
      have hlt : a < b := by omega
      have hadj : (Pgraph n).adj ⟨a, Nat.lt_of_le_of_lt hab hb⟩ ⟨a + 1, by omega⟩ = true := by
        unfold Pgraph; simp
      exact Reach.step hadj (ih (a + 1) b hb (by omega) (by omega))
  by_cases h : u.val ≤ v.val
  · exact step_up (v.val - u.val) u.val v.val v.isLt h rfl
  · exact (step_up (u.val - v.val) v.val u.val u.isLt (by omega) rfl).symm

theorem XGraph_connected_of_connected {k : Nat} {H : Graph k} (hc : IsConnected H) :
    IsConnected (XGraph H) := by
  have h1 : ∀ c : Fin k, ∀ (a b : Fin 11), adjBlock a.val b.val = true → (XGraph H).adj (pack c a) (pack c b) = true :=
    fun c a b hab => by rw [XGraph_adj_same]; exact hab
  have hto_root : ∀ (c : Fin k) (o : Fin 11), Reach (XGraph H) (pack c o) (pack c 0) := by
    intro c o
    rcases o with ⟨ov, ho⟩
    match ov with
    | 0 => exact Reach.refl _
    | 1 => exact Reach.step (h1 c 1 0 (by decide)) (Reach.refl _)
    | 2 => exact Reach.step (h1 c 2 1 (by decide)) (Reach.step (h1 c 1 0 (by decide)) (Reach.refl _))
    | 3 => exact Reach.step (h1 c 3 0 (by decide)) (Reach.refl _)
    | 4 => exact Reach.step (h1 c 4 3 (by decide)) (Reach.step (h1 c 3 0 (by decide)) (Reach.refl _))
    | 5 => exact Reach.step (h1 c 5 0 (by decide)) (Reach.refl _)
    | 6 => exact Reach.step (h1 c 6 5 (by decide)) (Reach.step (h1 c 5 0 (by decide)) (Reach.refl _))
    | 7 => exact Reach.step (h1 c 7 0 (by decide)) (Reach.refl _)
    | 8 => exact Reach.step (h1 c 8 7 (by decide)) (Reach.step (h1 c 7 0 (by decide)) (Reach.refl _))
    | 9 => exact Reach.step (h1 c 9 7 (by decide)) (Reach.step (h1 c 7 0 (by decide)) (Reach.refl _))
    | 10 => exact Reach.step (h1 c 10 9 (by decide)) (Reach.step (h1 c 9 7 (by decide)) (Reach.step (h1 c 7 0 (by decide)) (Reach.refl _)))
  have hroots : ∀ c1 c2 : Fin k, Reach H c1 c2 → Reach (XGraph H) (pack c1 0) (pack c2 0) := by
    intro c1 c2 hr
    induction hr with
    | refl _ => exact Reach.refl _
    | @step x y z hadj _ ih =>
      have hne : x ≠ y := fun he => by subst he; rw [H.loopless] at hadj; cases hadj
      have hrx : (XGraph H).adj (pack x 0) (pack y 0) = true := by
        rw [XGraph_adj_diff H hne]; simp [hadj]
      exact Reach.step hrx ih
  intro u v
  rw [← pack_div_mod u, ← pack_div_mod v]
  let cu : Fin k := ⟨u.val / 11, div_lt_k u⟩
  let ou : Fin 11 := ⟨u.val % 11, Nat.mod_lt _ (by omega)⟩
  let cv : Fin k := ⟨v.val / 11, div_lt_k v⟩
  let ov : Fin 11 := ⟨v.val % 11, Nat.mod_lt _ (by omega)⟩
  exact ((hto_root cu ou).trans (hroots cu cv (hc cu cv))).trans (hto_root cv ov).symm

private theorem finRange_mul_11 (k : Nat) :
    List.finRange (k * 11) = (List.finRange k).flatMap fun c => (List.finRange 11).map (pack c) := by
  apply List.ext_getElem
  · rw [List.length_finRange, List.length_flatMap]
    have hconst : (List.finRange k).map (fun c => ((List.finRange 11).map (pack c)).length) =
        List.replicate k 11 := by
      apply List.ext_getElem <;> simp
    have hrep : (List.replicate k 11).sum = k * 11 := by
      induction k with
      | zero => simp
      | succ k' _ => simp [List.replicate_succ]; omega
    rw [hconst, hrep]
  · intro i h1 h2; apply Fin.ext
    have haux : ∀ (m : Nat),
        ((List.range m).flatMap fun c2 => (List.range 11).map fun o => c2 * 11 + o) = List.range (m * 11) := by
      intro m; induction m with
      | zero => simp
      | succ m' ih =>
        rw [List.range_succ (n := m'), List.flatMap_append, ih, Nat.add_mul, Nat.one_mul, List.range_add]
        simp [List.range_succ]
    have hm1 : ((List.finRange k).flatMap fun c2 => (List.finRange 11).map (pack c2)).map Fin.val =
        (List.range k).flatMap fun c2 => (List.range 11).map fun o => c2 * 11 + o := by
      have hf1 : (List.finRange k).map Fin.val = List.range k := by apply List.ext_getElem <;> simp
      have hf2 : (List.finRange 11).map Fin.val = List.range 11 := by apply List.ext_getElem <;> simp
      rw [List.map_flatMap, ← hf1, List.flatMap_map]
      apply congrArg (fun f => List.flatMap f (List.finRange k))
      funext a; rw [List.map_map, ← hf2, List.map_map]; rfl
    have hm2 : (List.finRange (k * 11)).map Fin.val = List.range (k * 11) := by
      apply List.ext_getElem <;> simp
    have hvals := haux k; rw [← hm1, ← hm2] at hvals
    have hget := congrArg (fun l => l[i]?) hvals.symm
    have hi1 : i < ((List.finRange (k * 11)).map Fin.val).length := by rw [List.length_map]; exact h1
    have hi2 : i < (((List.finRange k).flatMap fun c2 => (List.finRange 11).map (pack c2)).map Fin.val).length := by
      rw [List.length_map]; exact h2
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
    simpa [List.getElem_map] using Option.some.inj hget

theorem XGraph_edgeCount {k : Nat} (H : Graph k) :
    edgeCount (XGraph H) = 10 * k + edgeCount H := by
  have hrow_sum : ∀ c : Fin k,
      ((List.finRange 11).map fun o1 =>
        ((List.finRange (k * 11)).filter fun b =>
          ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b).length).sum =
      10 + ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length := by
    intro c
    have hsplit_b : ∀ (o1 : Fin 11),
        ((List.finRange (k * 11)).filter fun b =>
          ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b).length =
        ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length +
        if o1.val = 0 then ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length else 0 := by
      intro o1
      have hflat : ∀ (xs : List (Fin k)) (p : Fin (k * 11) → Bool),
          (xs.flatMap fun c2 => (List.finRange 11).map (pack c2)).filter p =
          xs.flatMap fun c2 => ((List.finRange 11).map (pack c2)).filter p := fun _ _ => List.filter_flatMap
      rw [finRange_mul_11 k, hflat, List.length_flatMap]
      have hterm : ∀ c2 : Fin k,
          (((List.finRange 11).map (pack c2)).filter fun b =>
            ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b).length =
          if c2 = c then ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length
          else if o1.val = 0 && c.val < c2.val && H.adj c c2 then 1 else 0 := by
        intro c2
        rw [List.filter_map, List.length_map]
        by_cases hce : c2 = c
        · subst hce; simp only [↓reduceIte]; congr 1; apply List.filter_congr; intro o2 _
          dsimp only [Function.comp_def]; rw [XGraph_adj_same]; unfold pack; dsimp; simp
        · simp only [hce, ↓reduceIte]
          have hcongr : (List.finRange 11).filter (((fun b =>
              ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b) ∘ pack c2)) =
              (List.finRange 11).filter (fun o2 =>
                (o2.val == 0) && ((o1.val == 0) && decide (c.val < c2.val) && H.adj c c2)) := by
            apply List.filter_congr; intro o2 _
            dsimp only [Function.comp_def]; rw [XGraph_adj_diff H (Ne.symm hce)]
            cases ho1 : o1.val == 0 <;> cases ho2 : o2.val == 0 <;> simp
            have h1 := beq_iff_eq.mp ho1; have h2 := beq_iff_eq.mp ho2
            have hval_lt : ((pack c o1).val < (pack c2 o2).val) ↔ c.val < c2.val := by
              change c.val * 11 + o1.val < c2.val * 11 + o2.val ↔ c.val < c2.val
              rw [h1, h2]; omega
            simp [hval_lt]
          rw [hcongr]
          by_cases hcond : o1.val = 0 && c.val < c2.val && H.adj c c2
          · simp only [hcond, ↓reduceIte]
            have h' := Bool.and_eq_true _ _ |>.mp hcond
            have h'' := Bool.and_eq_true _ _ |>.mp h'.1
            have h0 : (o1.val == 0) = true := beq_iff_eq.mpr (by simpa using h''.1)
            have hlt : decide (c.val < c2.val) = true := h''.2
            simp only [h0, hlt, h'.2, Bool.and_true]
            decide
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            apply List.length_eq_zero_iff.mpr; apply List.filter_eq_nil_iff.mpr
            intro o2 _
            have hf : ((o1.val == 0) && decide (c.val < c2.val) && H.adj c c2) = false := by
              cases h0 : o1.val == 0 <;> cases hlt : decide (c.val < c2.val) <;> cases ha : H.adj c c2 <;> simp_all
            simp [hf]
      have hsum_split : ∀ (xs : List (Fin k)), xs.Nodup → c ∈ xs →
          (xs.map fun c2 => if c2 = c then ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length
            else if o1.val = 0 && c.val < c2.val && H.adj c c2 then 1 else 0).sum =
          ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length +
          if o1.val = 0 then (xs.filter fun c2 => (c.val < c2.val) && H.adj c c2).length else 0 := by
        intro xs hnd hcm; induction xs with
        | nil => cases hcm
        | cons a as ih =>
          have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases List.mem_cons.mp hcm with
          | inl he =>
            subst he; simp only [↓reduceIte, show ¬(c.val < c.val) by omega, decide_false, Bool.false_and]
            have hrest : ∀ (ys : List (Fin k)), c ∉ ys →
                (ys.map fun c2 => if c2 = c then ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length
                  else if o1.val = 0 && c.val < c2.val && H.adj c c2 then 1 else 0).sum =
                if o1.val = 0 then (ys.filter fun c2 => (c.val < c2.val) && H.adj c c2).length else 0 := by
              intro ys hny; induction ys with
              | nil => simp
              | cons b bs ihb =>
                have hne : b ≠ c := fun h => hny (h ▸ List.mem_cons_self)
                simp only [List.map_cons, List.sum_cons, List.filter_cons, hne, ↓reduceIte,
                  ihb (fun hm => hny (List.mem_cons_of_mem b hm))]
                by_cases h0 : o1.val = 0
                · simp only [h0, ↓reduceIte, decide_true, Bool.true_and]
                  cases decide (c.val < b.val) && H.adj c b <;> simp <;> omega
                · simp only [h0, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true, Nat.zero_add]
            rw [hrest as ha]; split <;> simp
          | inr hm =>
            have hne : a ≠ c := fun h => ha (h ▸ hm)
            simp only [hne, ↓reduceIte, ih hnd' hm]
            by_cases h0 : o1.val = 0
            · simp only [h0, ↓reduceIte, decide_true, Bool.true_and]
              cases decide (c.val < a.val) && H.adj c a <;> simp <;> omega
            · simp only [h0, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true, Nat.zero_add]
      have hmap_eq : (List.finRange k).map (fun c2 =>
          (((List.finRange 11).map (pack c2)).filter fun b =>
            ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b).length) =
          (List.finRange k).map (fun c2 =>
            if c2 = c then ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length
            else if o1.val = 0 && c.val < c2.val && H.adj c c2 then 1 else 0) := by
        apply List.map_congr_left; intro c2 _; exact hterm c2
      rw [hmap_eq, hsum_split _ (List.nodup_finRange k) (List.mem_finRange c)]
    have hmap_o : ((List.finRange 11).map fun o1 =>
        ((List.finRange (k * 11)).filter fun b =>
          ((pack c o1).val < b.val) && (XGraph H).adj (pack c o1) b).length) =
        (List.finRange 11).map (fun o1 =>
          ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length +
          if o1.val = 0 then ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length else 0) := by
      apply List.map_congr_left; intro o1 _; exact hsplit_b o1
    rw [hmap_o]
    have hadd_sum : ∀ (xs : List (Fin 11)) (f g : Fin 11 → Nat),
        (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
      intro xs f g; induction xs with | nil => simp | cons a as ih => simp [ih]; omega
    rw [hadd_sum]
    have h10 : ((List.finRange 11).map fun o1 =>
        ((List.finRange 11).filter fun o2 => (o1.val < o2.val) && adjBlock o1.val o2.val).length).sum = 10 := by decide
    have h0 : ((List.finRange 11).map fun o1 =>
        if o1.val = 0 then ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length else 0).sum =
        ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length := by
      simp [List.finRange_succ]
    rw [h10, h0]
  unfold edgeCount
  have hsum_flatMap : ∀ (xs : List (Fin k)) (g : Fin k → List Nat),
      (xs.flatMap g).sum = (xs.map fun c => (g c).sum).sum := by
    intro xs g; induction xs with | nil => simp | cons a as ih => simp [ih]
  have houter : ((List.finRange (k * 11)).map fun u =>
      ((List.finRange (k * 11)).filter fun v => (u.val < v.val) && (XGraph H).adj u v).length).sum =
      (((List.finRange k).flatMap fun c => (List.finRange 11).map (pack c)).map fun u =>
      ((List.finRange (k * 11)).filter fun v => (u.val < v.val) && (XGraph H).adj u v).length).sum :=
    congrArg (fun l => (l.map fun u =>
      ((List.finRange (k * 11)).filter fun v => (u.val < v.val) && (XGraph H).adj u v).length).sum) (finRange_mul_11 k)
  rw [houter, List.map_flatMap, hsum_flatMap]
  have hcongr : (List.finRange k).map (fun c =>
      (((List.finRange 11).map (pack c)).map fun u =>
        ((List.finRange (k * 11)).filter fun v => (u.val < v.val) && (XGraph H).adj u v).length).sum) =
      (List.finRange k).map (fun c =>
        10 + ((List.finRange k).filter fun c2 => (c.val < c2.val) && H.adj c c2).length) := by
    apply List.map_congr_left; intro c _
    rw [List.map_map]; exact hrow_sum c
  rw [hcongr]
  have hadd : ∀ (xs : List (Fin k)) (g : Fin k → Nat),
      (xs.map fun c => 10 + g c).sum = 10 * xs.length + (xs.map g).sum := by
    intro xs g; induction xs with | nil => simp | cons a as ih => simp [ih]; omega
  rw [hadd, List.length_finRange]

theorem XGraph_isTree_of_isTree {k : Nat} {H : Graph k} (ht : IsTree H) :
    IsTree (XGraph H) := by
  refine ⟨XGraph_connected_of_connected ht.1, ?_⟩
  rw [XGraph_edgeCount H]; have := ht.2; omega

theorem K2_isTree : IsTree K2 :=
  ⟨fun u v => by
    rcases u with ⟨uv, hu⟩; rcases v with ⟨vv, hv⟩
    have h1 : uv = 0 ∨ uv = 1 := by omega
    have h2 : vv = 0 ∨ vv = 1 := by omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Reach.refl _
    · exact Reach.step (by rfl) (Reach.refl _)
    · exact Reach.step (by rfl) (Reach.refl _)
    · exact Reach.refl _,
   by unfold edgeCount K2; rfl⟩

theorem exact_gammaLg_XH_empty {k : Nat} (hk : 1 ≤ k) (H : Graph k) :
    gammaLg (XGraph H) = (19 * k) / 2 := by
  have h := exact_gammaLg_XH hk H emptySet
  rw [rootPre_empty] at h
  exact h

theorem exact_gammaLg'_XH_empty {k : Nat} (hk : 1 ≤ k) (H : Graph k) :
    gammaLg' (XGraph H) = (19 * k + 1) / 2 := by
  have h := exact_gammaLg'_XH hk H emptySet
  rw [rootPre_empty] at h
  exact h

private theorem cast_graph_witness {a b : Nat} (h : a = b)
    (P : (n : Nat) → Graph n → Prop) (G : Graph a) (hp : P a G) :
    ∃ (G' : Graph b), P b G' := by
  cases h; exact ⟨G, hp⟩

/-- Disproof of Conjecture 6.7 (`arXiv:1807.02695`): `X(K_2)` is a 22-vertex connected tree
    with `gammaLg = 19`, `gammaLg' = 19`, and `6 * 22 = 132 < 133 = 7 * 19`. -/
theorem not_conjecture_6_7_connected_tree :
    ∃ (G : Graph 22),
      IsolateFree G ∧ IsTree G ∧
      gammaLg G = 19 ∧ gammaLg' G = 19 ∧
      6 * 22 < 7 * gammaLg G := by
  have hg : gammaLg (XGraph K2) = 19 := exact_gammaLg_XH_empty (k := 2) (by omega) K2
  have hg' : gammaLg' (XGraph K2) = 19 := exact_gammaLg'_XH_empty (k := 2) (by omega) K2
  have hpack : IsolateFree (XGraph K2) ∧ IsTree (XGraph K2) ∧
      gammaLg (XGraph K2) = 19 ∧ gammaLg' (XGraph K2) = 19 ∧
      6 * 22 < 7 * gammaLg (XGraph K2) :=
    ⟨XGraph_isolateFree K2, XGraph_isTree_of_isTree K2_isTree, hg, hg', by rw [hg]; omega⟩
  exact cast_graph_witness (show 2 * 11 = 22 from rfl)
    (fun n G => IsolateFree G ∧ IsTree G ∧ gammaLg G = 19 ∧ gammaLg' G = 19 ∧ 6 * 22 < 7 * gammaLg G)
    (XGraph K2) hpack

/-- Infinite family of connected trees `X(P_{2m})` on `22m` vertices with `gammaLg = gammaLg' = 19m`. -/
theorem infinite_connected_tree_19_22 (m : Nat) (hm : 1 ≤ m) :
    ∃ (G : Graph ((2 * m) * 11)),
      IsolateFree G ∧ IsTree G ∧
      gammaLg G = 19 * m ∧ gammaLg' G = 19 * m ∧
      6 * ((2 * m) * 11) < 7 * gammaLg G := by
  have hg : gammaLg (XGraph (Pgraph (2 * m))) = 19 * m := by
    have h := exact_gammaLg_XH_empty (k := 2 * m) (by omega) (Pgraph (2 * m)); omega
  have hg' : gammaLg' (XGraph (Pgraph (2 * m))) = 19 * m := by
    have h := exact_gammaLg'_XH_empty (k := 2 * m) (by omega) (Pgraph (2 * m)); omega
  exact ⟨XGraph (Pgraph (2 * m)), XGraph_isolateFree _,
    XGraph_isTree_of_isTree ⟨Pgraph_connected, Pgraph_edgeCount (2 * m) (by omega)⟩, hg, hg', by rw [hg]; omega⟩

/-- Infinite disconnected family `X(edgeless (2m))` (`m` disjoint copies of the 22-vertex forest). -/
theorem infinite_disconnected_19_22 (m : Nat) (hm : 1 ≤ m) :
    ∃ (G : Graph ((2 * m) * 11)),
      IsolateFree G ∧
      gammaLg G = 19 * m ∧ gammaLg' G = 19 * m ∧
      6 * ((2 * m) * 11) < 7 * gammaLg G := by
  have hg : gammaLg (XGraph (edgeless (2 * m))) = 19 * m := by
    have h := exact_gammaLg_XH_empty (k := 2 * m) (by omega) (edgeless (2 * m)); omega
  have hg' : gammaLg' (XGraph (edgeless (2 * m))) = 19 * m := by
    have h := exact_gammaLg'_XH_empty (k := 2 * m) (by omega) (edgeless (2 * m)); omega
  exact ⟨XGraph (edgeless (2 * m)), XGraph_isolateFree _, hg, hg', by rw [hg]; omega⟩

/-- Refutes every additive relaxation `gammaLg(G) <= (6/7) n(G) + C` even for connected trees. -/
theorem refutes_additive_constant (C : Nat) :
    ∃ (n : Nat) (G : Graph n),
      IsolateFree G ∧ IsTree G ∧ 6 * n + 7 * C < 7 * gammaLg G := by
  let m := 7 * C + 1
  obtain ⟨G, hiso, htree, hg, _, _⟩ := infinite_connected_tree_19_22 m (by omega)
  exact ⟨(2 * m) * 11, G, hiso, htree, by rw [hg]; omega⟩

end LDomGame
