module

public import LDomGame.BlockX

/-!
# Audit File for L-Domination Game Conjecture 6.7 Disproof

Independently unfolds all game rules to primitive definitions matching
Bresar et al., Aequationes Mathematicae 93 (2019), 1085-1109 (arXiv:1807.02695),
verifies exact small-graph sanity controls (K_2 = 2, P_4 = 3, S(K_{1,3}) = (6, 6)),
and checks the dependency footprints of all main theorems.
-/

@[expose] public section

namespace AuditLDomGame

open LDomGame

/-- Unfolded audit statement matching the paper's exact definition of the L-domination game:
    `isForb` checks `v ∈ P ∨ N[v] ⊆ M` (closed neighborhood test),
    `play` updates `(P ∪ {v}, M ∪ N(v))` (open neighborhood marking). -/
theorem audit_exact_gammaLg_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    gameVal (XGraph H) (k * 11) true { played := emptySet, marked := rootPre A } = (19 * k) / 2 :=
  exact_gammaLg_XH hk H A

theorem audit_exact_gammaLg'_XH {k : Nat} (hk : 1 ≤ k) (H : Graph k) (A : VSet k) :
    gameVal (XGraph H) (k * 11) false { played := emptySet, marked := rootPre A } = (19 * k + 1) / 2 :=
  exact_gammaLg'_XH hk H A

theorem audit_not_conjecture_6_7_connected_tree :
    ∃ (G : Graph 22),
      (∀ v : Fin 22, ∃ u : Fin 22, G.adj v u = true) ∧
      (∀ u v : Fin 22, Reach G u v) ∧
      edgeCount G + 1 = 22 ∧
      gammaLg G = 19 ∧ gammaLg' G = 19 ∧
      6 * 22 < 7 * gammaLg G := by
  obtain ⟨G, hiso, ⟨hconn, hedge⟩, hg, hg', hgt⟩ := not_conjecture_6_7_connected_tree
  exact ⟨G, hiso, hconn, hedge, hg, hg', hgt⟩

theorem audit_infinite_connected_tree_19_22 (m : Nat) (hm : 1 ≤ m) :
    ∃ (G : Graph ((2 * m) * 11)),
      (∀ v : Fin ((2 * m) * 11), ∃ u : Fin ((2 * m) * 11), G.adj v u = true) ∧
      (∀ u v : Fin ((2 * m) * 11), Reach G u v) ∧
      edgeCount G + 1 = (2 * m) * 11 ∧
      gammaLg G = 19 * m ∧ gammaLg' G = 19 * m ∧
      6 * ((2 * m) * 11) < 7 * gammaLg G := by
  obtain ⟨G, hiso, ⟨hconn, hedge⟩, hg, hg', hgt⟩ := infinite_connected_tree_19_22 m hm
  exact ⟨G, hiso, hconn, hedge, hg, hg', hgt⟩

/-- Small sanity controls matching exact values: `gammaLg(K_2) = 2` and `gammaLg(P_4) = 3`. -/
theorem audit_K2_gammaLg : gammaLg K2 = 2 := by decide

theorem audit_P4_gammaLg : gammaLg (Pgraph 4) = 3 := by decide

/-- The subdivided star `S(K_{1,3})` on 7 vertices (root `0`, arms `0-1-2, 0-3-4, 0-5-6`):
    exact boundary graph with `gammaLg = gammaLg' = 6 = (6/7) * 7`. -/
def Y7 : Graph 7 where
  adj a b :=
    let x := a.val; let y := b.val
    (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 1 && y == 2) || (x == 2 && y == 1) ||
    (x == 0 && y == 3) || (x == 3 && y == 0) || (x == 3 && y == 4) || (x == 4 && y == 3) ||
    (x == 0 && y == 5) || (x == 5 && y == 0) || (x == 5 && y == 6) || (x == 6 && y == 5)
  symm a b := by revert a b; decide
  loopless a := by revert a; decide

private theorem y7_wf_nonroot (s : State 7)
    (hwf : WellFormed Y7 s)
    (hnr : ∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true)
    (v : Fin 7) :
    WellFormed Y7 (play Y7 s v) ∧
    (∀ o : Fin 7, o.val ≠ 0 → (play Y7 s v).marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ (play Y7 s v).played w = true) := by
  refine ⟨wellFormed_play hwf v, fun o ho hm => ?_⟩
  unfold play at hm
  rcases Bool.or_eq_true _ _ |>.mp hm with h1 | h2
  · obtain ⟨w, hw, hp⟩ := hnr o ho h1; exact ⟨w, hw, play_played_mono _ _ _ _ hp⟩
  · exact ⟨v, h2, play_played_self _ _ _⟩

private theorem y7_adj_yx : ∀ j : Fin 3, Y7.adj ⟨2 * j.val + 2, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = true := by decide
private theorem y7_adj_xy : ∀ j : Fin 3, Y7.adj ⟨2 * j.val + 1, by omega⟩ ⟨2 * j.val + 2, by omega⟩ = true := by decide
private theorem y7_adj_0x : ∀ j : Fin 3, Y7.adj 0 ⟨2 * j.val + 1, by omega⟩ = true := by decide
private theorem y7_nbr_x : ∀ (j : Fin 3) (u : Fin 7), Y7.adj u ⟨2 * j.val + 1, by omega⟩ = true →
    u = 0 ∨ u = ⟨2 * j.val + 2, by omega⟩ := by decide
private theorem y7_nbr_y : ∀ (j : Fin 3) (u : Fin 7), Y7.adj u ⟨2 * j.val + 2, by omega⟩ = true →
    u = ⟨2 * j.val + 1, by omega⟩ := by decide

private theorem y7_isLegal_y (s : State 7)
    (hnr : ∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true)
    (i : Fin 3)
    (hyp : s.played ⟨2 * i.val + 2, by omega⟩ = false)
    (hbl : s.played 0 = false ∨ s.played ⟨2 * i.val + 1, by omega⟩ = false) :
    isLegal Y7 s ⟨2 * i.val + 2, by omega⟩ = true := by
  let x : Fin 7 := ⟨2 * i.val + 1, by omega⟩
  let y : Fin 7 := ⟨2 * i.val + 2, by omega⟩
  have hxy : Y7.adj y x = true := y7_adj_yx i
  rcases hbl with hr | hx
  · refine (isLegal_iff _ _ _).mpr ⟨hyp, x, by unfold closedNbr; exact Bool.or_eq_true _ _ |>.mpr (Or.inr (by dsimp [y] at hxy; exact hxy)), ?_⟩
    cases hm : s.marked x with
    | false => rfl
    | true =>
      obtain ⟨w, hw, hwp⟩ := hnr x (by dsimp [x]; omega) hm
      rcases y7_nbr_x i w hw with rfl | rfl
      · rw [hr] at hwp; cases hwp
      · rw [hyp] at hwp; cases hwp
  · refine (isLegal_iff _ _ _).mpr ⟨hyp, y, closedNbr_self _ _, ?_⟩
    cases hm : s.marked y with
    | false => rfl
    | true =>
      obtain ⟨w, hw, hwp⟩ := hnr y (by dsimp [y]; omega) hm
      have hwy : w = x := y7_nbr_y i w hw
      subst hwy; rw [hx] at hwp; cases hwp

private theorem y7_isLegal_sup (s : State 7)
    (hnr : ∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true)
    (i : Fin 3) (hwp : s.played ⟨2 * i.val + 1, by omega⟩ = false) :
    isLegal Y7 s ⟨2 * i.val + 1, by omega⟩ = true := by
  let x : Fin 7 := ⟨2 * i.val + 1, by omega⟩
  let y : Fin 7 := ⟨2 * i.val + 2, by omega⟩
  have hxy : Y7.adj x y = true := y7_adj_xy i
  refine (isLegal_iff _ _ _).mpr ⟨hwp, y, by unfold closedNbr; exact Bool.or_eq_true _ _ |>.mpr (Or.inr (by dsimp [x] at hxy; exact hxy)), ?_⟩
  cases hm : s.marked y with
  | false => rfl
  | true =>
    obtain ⟨w, hw, hwp'⟩ := hnr y (by dsimp [y]; omega) hm
    have hwy : w = x := y7_nbr_y i w hw
    subst hwy; rw [hwp] at hwp'; cases hwp'

private def y7Done (s : State 7) : Nat := b2n (s.played 2) + b2n (s.played 4) + b2n (s.played 6)
private def y7Blk (s : State 7) : Nat := b2n (s.played 0) + b2n (s.played 1) + b2n (s.played 3) + b2n (s.played 5)
private def y7Sup (s : State 7) : Nat := b2n (s.played 1) + b2n (s.played 3) + b2n (s.played 5)
private def y7Def (s : State 7) : Nat :=
  (3 - y7Sup s) +
  if s.played 0 then 2 - Nat.min (y7Done s) 2
  else if y7Done s = 3 then 0 else Nat.max (3 - y7Done s) 1

private theorem y7_play_leaf_counters (s : State 7) (i : Fin 3)
    (hyp : s.played ⟨2 * i.val + 2, by omega⟩ = false) :
    let y : Fin 7 := ⟨2 * i.val + 2, by omega⟩
    y7Blk (play Y7 s y) = y7Blk s ∧ y7Done (play Y7 s y) = y7Done s + 1 := by
  intro y
  have hoth : ∀ u : Fin 7, u ≠ y → (play Y7 s y).played u = s.played u := fun _ h => play_played_other Y7 s h
  have hself : (play Y7 s y).played y = true := play_played_self Y7 s y
  refine ⟨?_, ?_⟩
  · unfold y7Blk
    rw [hoth 0 (by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega),
        hoth 1 (by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega),
        hoth 3 (by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega),
        hoth 5 (by intro h; have := congrArg Fin.val h; dsimp [y] at this; omega)]
  · rcases i with ⟨iv, hiv⟩
    have hic : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    unfold y7Done b2n
    rcases hic with rfl | rfl | rfl
    · have hy2 : y = 2 := Fin.ext rfl
      have hs2 : (play Y7 s y).played 2 = true := by rw [← hy2]; exact hself
      have hp2 : s.played 2 = false := by rw [← hy2]; exact hyp
      rw [hs2, hp2, hoth 4 (by rw [hy2]; decide), hoth 6 (by rw [hy2]; decide)]; simp; omega
    · have hy4 : y = 4 := Fin.ext rfl
      have hs4 : (play Y7 s y).played 4 = true := by rw [← hy4]; exact hself
      have hp4 : s.played 4 = false := by rw [← hy4]; exact hyp
      rw [hs4, hp4, hoth 2 (by rw [hy4]; decide), hoth 6 (by rw [hy4]; decide)]; simp; omega
    · have hy6 : y = 6 := Fin.ext rfl
      have hs6 : (play Y7 s y).played 6 = true := by rw [← hy6]; exact hself
      have hp6 : s.played 6 = false := by rw [← hy6]; exact hyp
      rw [hs6, hp6, hoth 2 (by rw [hy6]; decide), hoth 4 (by rw [hy6]; decide)]; simp

private theorem y7_exists_y (s : State 7)
    (hnr : ∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true)
    (hy : y7Done s < 2 ∧ y7Blk s ≤ y7Done s + 1) :
    ∃ i : Fin 3, s.played ⟨2 * i.val + 2, by omega⟩ = false ∧ isLegal Y7 s ⟨2 * i.val + 2, by omega⟩ = true := by
  have hall : ∃ i : Fin 3, s.played ⟨2 * i.val + 2, by omega⟩ = false ∧
      (s.played 0 = false ∨ s.played ⟨2 * i.val + 1, by omega⟩ = false) := by
    unfold y7Done y7Blk b2n at hy
    by_cases h0 : s.played 0 = false
    · by_cases h2 : s.played 2 = false
      · exact ⟨0, h2, Or.inl h0⟩
      by_cases h4 : s.played 4 = false
      · exact ⟨1, h4, Or.inl h0⟩
      by_cases h6 : s.played 6 = false
      · exact ⟨2, h6, Or.inl h0⟩
      simp [h2, h4, h6] at hy
    · have h0t : s.played 0 = true := by cases h : s.played 0 <;> simp_all
      by_cases h2 : s.played 2 = false ∧ s.played 1 = false
      · exact ⟨0, h2.1, Or.inr h2.2⟩
      by_cases h4 : s.played 4 = false ∧ s.played 3 = false
      · exact ⟨1, h4.1, Or.inr h4.2⟩
      by_cases h6 : s.played 6 = false ∧ s.played 5 = false
      · exact ⟨2, h6.1, Or.inr h6.2⟩
      cases ha1 : s.played 1 <;> cases ha2 : s.played 2 <;>
      cases ha3 : s.played 3 <;> cases ha4 : s.played 4 <;>
      cases ha5 : s.played 5 <;> cases ha6 : s.played 6 <;>
      simp [h0t, ha1, ha2, ha3, ha4, ha5, ha6] at h2 h4 h6 hy
  obtain ⟨i, hup, hbl⟩ := hall
  exact ⟨i, hup, y7_isLegal_y s hnr i hup hbl⟩

private theorem y7_def_step_arith (r r' y y' : Nat) (hr : r ≤ r') (hr1 : r' ≤ 1)
    (hy : y ≤ y') (hy1 : y' ≤ y + 1) (hy3 : y' ≤ 3) (hmut : r = r' ∨ y = y') :
    (if r = 1 then 2 - Nat.min y 2 else if y = 3 then 0 else Nat.max (3 - y) 1) ≤
    (if r' = 1 then 2 - Nat.min y' 2 else if y' = 3 then 0 else Nat.max (3 - y') 1) + 1 := by
  by_cases h1 : r = 1 <;> by_cases h2 : r' = 1 <;>
  by_cases hy0 : y = 3 <;> by_cases hy0' : y' = 3 <;>
  simp only [h1, h2, hy0, hy0', ↓reduceIte, Nat.min_def, Nat.max_def] <;>
  rcases hmut with rfl | rfl <;>
  repeat first | exact Nat.zero_le _ | omega | split

private theorem y7_play_def_ge (s : State 7) (v : Fin 7) (_hp : s.played v = false) :
    y7Def s ≤ y7Def (play Y7 s v) + 1 := by
  let s' := play Y7 s v
  have hoth : ∀ u : Fin 7, u ≠ v → s'.played u = s.played u := fun _ h => play_played_other Y7 s h
  have hself : s'.played v = true := play_played_self Y7 s v
  have hb : ∀ u : Fin 7, b2n (s.played u) ≤ b2n (s'.played u) := by
    intro u; by_cases h : u = v
    · subst h; simp [hself, b2n]; cases s.played u <;> decide
    · rw [hoth u h]; omega
  have hsame : ∀ u : Fin 7, u.val ≠ v.val → b2n (s'.played u) = b2n (s.played u) := by
    intro u hne; rw [hoth u (fun he => hne (congrArg Fin.val he))]
  have hinc : ∀ u : Fin 7, b2n (s'.played u) ≤ b2n (s.played u) + 1 := by
    intro u; have := b2n_le_one (s'.played u); omega
  have hr_le : b2n (s.played 0) ≤ b2n (s'.played 0) := hb 0
  have hy_le : y7Done s ≤ y7Done s' := by unfold y7Done; have := hb 2; have := hb 4; have := hb 6; omega
  have hy_max : y7Done s' ≤ y7Done s + 1 := by
    unfold y7Done
    by_cases h2 : v.val = 2
    · rw [hsame 4 (by omega), hsame 6 (by omega)]; have := hinc 2; omega
    by_cases h4 : v.val = 4
    · rw [hsame 2 (by omega), hsame 6 (by omega)]; have := hinc 4; omega
    by_cases h6 : v.val = 6
    · rw [hsame 2 (by omega), hsame 4 (by omega)]; have := hinc 6; omega
    rw [hsame 2 (by omega), hsame 4 (by omega), hsame 6 (by omega)]; omega
  have hs_max : y7Sup s' ≤ y7Sup s + 1 := by
    unfold y7Sup
    by_cases h1 : v.val = 1
    · rw [hsame 3 (by omega), hsame 5 (by omega)]; have := hinc 1; omega
    by_cases h3 : v.val = 3
    · rw [hsame 1 (by omega), hsame 5 (by omega)]; have := hinc 3; omega
    by_cases h5 : v.val = 5
    · rw [hsame 1 (by omega), hsame 3 (by omega)]; have := hinc 5; omega
    rw [hsame 1 (by omega), hsame 3 (by omega), hsame 5 (by omega)]; omega
  have hmut : b2n (s.played 0) = b2n (s'.played 0) ∨ y7Done s = y7Done s' := by
    by_cases h0 : v.val = 0
    · right; unfold y7Done; rw [hsame 2 (by omega), hsame 4 (by omega), hsame 6 (by omega)]
    · left; exact (hsame 0 (by omega)).symm
  have hy_le3 : y7Done s' ≤ 3 := by
    unfold y7Done; have := b2n_le_one (s'.played 2); have := b2n_le_one (s'.played 4); have := b2n_le_one (s'.played 6); omega
  have hstep := y7_def_step_arith (b2n (s.played 0)) (b2n (s'.played 0)) (y7Done s) (y7Done s')
    hr_le (b2n_le_one _) hy_le hy_max hy_le3 hmut
  have hmut_sup : y7Sup s = y7Sup s' ∨ (b2n (s.played 0) = b2n (s'.played 0) ∧ y7Done s = y7Done s') := by
    by_cases hs : v.val = 1 ∨ v.val = 3 ∨ v.val = 5
    · right; refine ⟨(hsame 0 (by omega)).symm, ?_⟩
      unfold y7Done; rw [hsame 2 (by omega), hsame 4 (by omega), hsame 6 (by omega)]
    · left; unfold y7Sup; rw [hsame 1 (by omega), hsame 3 (by omega), hsame 5 (by omega)]
  have hdef_eq : ∀ s0 : State 7, y7Def s0 = (3 - y7Sup s0) +
      (if b2n (s0.played 0) = 1 then 2 - Nat.min (y7Done s0) 2
       else if y7Done s0 = 3 then 0 else Nat.max (3 - y7Done s0) 1) := by
    intro s0; unfold y7Def b2n; cases s0.played 0 <;> simp
  rw [hdef_eq s, hdef_eq s']
  rcases hmut_sup with hseq | ⟨hreq, hyeq⟩
  · rw [hseq]; omega
  · rw [hreq, hyeq]; omega

private theorem y7_spare (s : State 7)
    (hnr : ∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true)
    (hok : y7Done s < 2 → y7Blk s ≤ y7Done s) (hpos : 0 < y7Def s) :
    ∃ u : Fin 7, isLegal Y7 s u = true ∧
      (y7Done (play Y7 s u) < 2 → y7Blk (play Y7 s u) ≤ y7Done (play Y7 s u)) ∧
      y7Def s ≤ y7Def (play Y7 s u) + 1 := by
  by_cases hy : y7Done s < 2
  · obtain ⟨i, hup, hleg⟩ := y7_exists_y s hnr ⟨hy, by have := hok hy; omega⟩
    let y : Fin 7 := ⟨2 * i.val + 2, by omega⟩
    obtain ⟨hyb, hyd⟩ := y7_play_leaf_counters s i hup
    exact ⟨y, hleg, fun _ => by dsimp only [y] at hyb hyd ⊢; have := hok hy; omega, y7_play_def_ge s y hup⟩
  · by_cases hs : y7Sup s < 3
    · have hex : ∃ i : Fin 3, s.played ⟨2 * i.val + 1, by omega⟩ = false := by
        unfold y7Sup b2n at hs
        cases h1 : s.played 1; exact ⟨0, h1⟩
        cases h3 : s.played 3; exact ⟨1, h3⟩
        cases h5 : s.played 5; exact ⟨2, h5⟩
        simp [h1, h3, h5] at hs
      obtain ⟨i, hwp⟩ := hex
      let w : Fin 7 := ⟨2 * i.val + 1, by omega⟩
      have hyd : y7Done (play Y7 s w) = y7Done s := by
        unfold y7Done; rw [play_played_other Y7 s (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega),
                           play_played_other Y7 s (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega),
                           play_played_other Y7 s (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)]
      exact ⟨w, y7_isLegal_sup s hnr i hwp, fun h => by omega, y7_play_def_ge s w hwp⟩
    · have h0 : s.played 0 = false ∧ y7Done s < 3 := by
        unfold y7Def at hpos
        cases hr : s.played 0 <;> simp [hr] at hpos
        · by_cases h3 : y7Done s = 3
          · simp [h3] at hpos; omega
          · have : y7Done s ≤ 3 := by
              unfold y7Done b2n; cases s.played 2 <;> cases s.played 4 <;> cases s.played 6 <;> decide
            exact ⟨rfl, by omega⟩
        · simp only [Nat.min_def] at hpos; split at hpos <;> omega
      have hex : ∃ i : Fin 3, s.played ⟨2 * i.val + 2, by omega⟩ = false := by
        unfold y7Done b2n at h0
        cases h2 : s.played 2; exact ⟨0, h2⟩
        cases h4 : s.played 4; exact ⟨1, h4⟩
        cases h6 : s.played 6; exact ⟨2, h6⟩
        simp [h2, h4, h6] at h0
      obtain ⟨i, hyp⟩ := hex
      have hleg : isLegal Y7 s 0 = true := by
        refine (isLegal_iff _ _ _).mpr ⟨h0.1, ⟨2 * i.val + 1, by omega⟩, by unfold closedNbr; simp [y7_adj_0x i], ?_⟩
        cases hm : s.marked ⟨2 * i.val + 1, by omega⟩ with
        | false => rfl
        | true =>
          obtain ⟨w, hw, hwp⟩ := hnr ⟨2 * i.val + 1, by omega⟩ (by dsimp; omega) hm
          rcases y7_nbr_x i w hw with rfl | rfl
          · rw [h0.1] at hwp; cases hwp
          · rw [hyp] at hwp; cases hwp
      have hyd : y7Done (play Y7 s 0) = y7Done s := by
        unfold y7Done; rw [play_played_other Y7 s (by decide), play_played_other Y7 s (by decide), play_played_other Y7 s (by decide)]
      exact ⟨0, hleg, fun h => by omega, y7_play_def_ge s 0 h0.1⟩

private theorem y7_staller : ∀ (m : Nat) (s : State 7),
    WellFormed Y7 s →
    (∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true) →
    (y7Done s < 2 → y7Blk s ≤ y7Done s) →
    m ≤ y7Def s →
    StallerForces Y7 s true m := by
  suffices hstrong : ∀ (n m : Nat) (s : State 7),
      m ≤ n → WellFormed Y7 s →
      (∀ o : Fin 7, o.val ≠ 0 → s.marked o = true → ∃ w : Fin 7, Y7.adj w o = true ∧ s.played w = true) →
      (y7Done s < 2 → y7Blk s ≤ y7Done s) →
      m ≤ y7Def s → StallerForces Y7 s true m from
    fun m s => hstrong m m s (Nat.le_refl m)
  intro n; induction n with
  | zero =>
    intro m s hm _ _ _ _
    have : m = 0 := by omega
    subst this; exact StallerForces.zero s true
  | succ n' ih =>
    intro m
    match m with
    | 0 => intro s _ _ _ _ _; exact StallerForces.zero s true
    | 1 =>
      intro s _ hwf hnr hok hle
      obtain ⟨u0, hleg0, _, _⟩ := y7_spare s hnr hok (by omega)
      exact StallerForces.dom ⟨u0, hleg0⟩ (fun _ _ => StallerForces.zero _ _)
    | m'' + 2 =>
      intro s hm hwf hnr hok hle
      obtain ⟨u0, hleg0, _, _⟩ := y7_spare s hnr hok (by omega)
      refine StallerForces.dom ⟨u0, hleg0⟩ ?_
      intro v hv
      have hp := ((isLegal_iff _ _ _).mp hv).1
      let s1 := play Y7 s v
      have ⟨hwf1, hnr1⟩ := y7_wf_nonroot s hwf hnr v
      have hdef1 := y7_play_def_ge s v hp
      have hok1 : (y7Done s1 < 2 → y7Blk s1 ≤ y7Done s1) ∨ (y7Done s1 < 2 ∧ y7Blk s1 ≤ y7Done s1 + 1) := by
        have hoth : ∀ u : Fin 7, u ≠ v → s1.played u = s.played u := fun _ h => play_played_other Y7 s h
        have hself : s1.played v = true := play_played_self Y7 s v
        have hy_mono : y7Done s ≤ y7Done s1 := by
          have m0 : ∀ u : Fin 7, b2n (s.played u) ≤ b2n (s1.played u) := fun u => by
            unfold b2n; cases hu : s.played u
            · simp
            · rw [play_played_mono Y7 s v u hu]; simp
          unfold y7Done; have := m0 2; have := m0 4; have := m0 6; omega
        rcases v with ⟨vv, hvv⟩
        have hvc : vv = 0 ∨ vv = 1 ∨ vv = 2 ∨ vv = 3 ∨ vv = 4 ∨ vv = 5 ∨ vv = 6 := by omega
        rcases hvc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · by_cases hyl : y7Done s1 < 2
          · right; refine ⟨hyl, ?_⟩; have := hok (by omega)
            have hs0 : s1.played 0 = true := hself; have hp0 : s.played 0 = false := hp
            unfold y7Blk b2n at this ⊢; rw [hp0] at this; rw [hs0, hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp; omega
          · left; intro h; omega
        · by_cases hyl : y7Done s1 < 2
          · right; refine ⟨hyl, ?_⟩; have := hok (by omega)
            have hs1 : s1.played 1 = true := hself; have hp1 : s.played 1 = false := hp
            unfold y7Blk b2n at this ⊢; rw [hp1] at this; rw [hs1, hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp; omega
          · left; intro h; omega
        · left; intro hyl; have := hok (by omega)
          have hb : y7Blk s1 = y7Blk s := by
            unfold y7Blk
            rw [hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          omega
        · by_cases hyl : y7Done s1 < 2
          · right; refine ⟨hyl, ?_⟩; have := hok (by omega)
            have hs3 : s1.played 3 = true := hself; have hp3 : s.played 3 = false := hp
            unfold y7Blk b2n at this ⊢; rw [hp3] at this; rw [hs3, hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp; omega
          · left; intro h; omega
        · left; intro hyl; have := hok (by omega)
          have hb : y7Blk s1 = y7Blk s := by
            unfold y7Blk
            rw [hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          omega
        · by_cases hyl : y7Done s1 < 2
          · right; refine ⟨hyl, ?_⟩; have := hok (by omega)
            have hs5 : s1.played 5 = true := hself; have hp5 : s.played 5 = false := hp
            unfold y7Blk b2n at this ⊢; rw [hp5] at this; rw [hs5, hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega), hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]; simp; omega
          · left; intro h; omega
        · left; intro hyl; have := hok (by omega)
          have hb : y7Blk s1 = y7Blk s := by
            unfold y7Blk
            rw [hoth 0 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 1 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 3 (by intro h; have := congrArg Fin.val h; dsimp at this; omega),
                hoth 5 (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          omega
      rcases hok1 with hok1_ok | hneed_y
      · obtain ⟨u, hleg_u, hok2, hdef2⟩ := y7_spare s1 hnr1 hok1_ok (by dsimp only [s1] at hdef1 ⊢; omega)
        have ⟨hwf2, hnr2⟩ := y7_wf_nonroot s1 hwf1 hnr1 u
        exact StallerForces.stal u hleg_u (ih m'' _ (by omega) hwf2 hnr2 hok2 (by dsimp only [s1] at hdef1 hdef2 ⊢; omega))
      · obtain ⟨i, hyp, hleg_y⟩ := y7_exists_y s1 hnr1 hneed_y
        let y : Fin 7 := ⟨2 * i.val + 2, by omega⟩
        have ⟨hwf2, hnr2⟩ := y7_wf_nonroot s1 hwf1 hnr1 y
        have hdef2 := y7_play_def_ge s1 y hyp
        obtain ⟨hyb, hyd⟩ := y7_play_leaf_counters s1 i hyp
        exact StallerForces.stal y hleg_y (ih m'' _ (by omega) hwf2 hnr2 (fun _ => by dsimp only [s1, y] at hyb hyd hneed_y ⊢; omega) (by dsimp only [s1, y] at hdef1 hdef2 ⊢; omega))

private def y7IsPool (v : Fin 7) : Bool := v.val == 2 || v.val == 4 || v.val == 6
private def y7PoolP (s : State 7) : Nat := countSet (fun v => y7IsPool v && s.played v)
private def y7PoolF (s : State 7) : Nat := countSet (fun v => y7IsPool v && !s.played v && isForb Y7 s v)

private theorem y7_pool_adj_0 : ∀ lp : Fin 7, y7IsPool lp = true → Y7.adj 0 ⟨lp.val - 1, by omega⟩ = true := by decide
private theorem y7_pool_adj_wl : ∀ lp : Fin 7, y7IsPool lp = true → Y7.adj ⟨lp.val - 1, by omega⟩ lp = true := by decide
private theorem y7_pool_np : ∀ lp : Fin 7, y7IsPool lp = true → y7IsPool ⟨lp.val - 1, by omega⟩ = false := by decide
private theorem y7_pool_ne0 : ∀ lp : Fin 7, y7IsPool lp = true → (0 : Fin 7) ≠ ⟨lp.val - 1, by omega⟩ := by decide
private theorem y7_pool_cnbr : ∀ (lp v : Fin 7), y7IsPool lp = true → v ≠ lp →
    closedNbr Y7 lp v = true → v = ⟨lp.val - 1, by omega⟩ := by decide

private theorem y7_dom_upper (p0 : Nat) (hp0 : p0 ≤ 1) :
    ∀ (u : Nat) (s : State 7) (turn : Bool) (l : Nat),
      unplayedCount s = u → WellFormed Y7 s → l ≤ y7PoolF s →
      y7PoolP s + (if turn then 0 else 1) ≤ b2n (s.played 0) + l + p0 →
      ∃ M, DomLimits Y7 s turn M ∧ countSet s.played + M ≤ 6 := by
  have hpool_tot : countSet y7IsPool = 3 := by decide
  have hpart : ∀ s : State 7, (∀ a : Fin 7, y7IsPool a = true → isLegal Y7 s a = false) → y7PoolP s + y7PoolF s = 3 := by
    intro s hnp
    have haux : ∀ xs : List (Fin 7),
        (xs.filter fun a => y7IsPool a && s.played a).length +
        (xs.filter fun a => y7IsPool a && !s.played a && isForb Y7 s a).length =
        (xs.filter y7IsPool).length := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons]
        cases hl : y7IsPool a with
        | false => simp; exact ih
        | true =>
          cases hp : s.played a with
          | true => simp; omega
          | false =>
            have hnl := hnp a hl
            have hf : isForb Y7 s a = true := by unfold isLegal at hnl; cases h : isForb Y7 s a <;> simp [h] at hnl ⊢
            simp [hf]; omega
    have := haux (List.finRange 7)
    change y7PoolP s + y7PoolF s = countSet y7IsPool at this
    rw [this, hpool_tot]
  have hfp_le : ∀ s : State 7, y7PoolF s ≤ unplayedCount s := fun _ =>
    countSet_mono (fun a ha => (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ha).1).2)
  have hphase3 : ∀ (u : Nat) (s : State 7) (turn : Bool),
      unplayedCount s = u → (∀ a, y7IsPool a = true → isLegal Y7 s a = false) → 1 ≤ y7PoolF s →
      ∃ M, DomLimits Y7 s turn M ∧ countSet s.played + M ≤ 6 := by
    intro u; induction u with
    | zero =>
      intro s turn hu _ hd
      refine ⟨0, DomLimits.term (fun v => ?_), by have := hfp_le s; have := countSet_add_unplayedCount s; omega⟩
      cases hv : isLegal Y7 s v; rfl
      have := unplayedCount_play_lt (G := Y7) ((isLegal_iff _ _ _).mp hv).1; omega
    | succ u' ih =>
      intro s turn hu hnp hd
      have hstep : ∀ v : Fin 7, isLegal Y7 s v = true →
          ∃ M', DomLimits Y7 (play Y7 s v) (!turn) M' ∧ countSet (play Y7 s v).played + M' ≤ 6 := by
        intro v hv
        have hnv : y7IsPool v = false := by cases h : y7IsPool v; rfl; rw [hnp v h] at hv; cases hv
        have hfp_eq : y7PoolF s ≤ y7PoolF (play Y7 s v) :=
          countSet_mono (fun a ha => by
            have h1 := Bool.and_eq_true _ _ |>.mp ha; have h2 := Bool.and_eq_true _ _ |>.mp h1.1
            have hne : a ≠ v := fun he => by subst he; rw [hnv] at h2; cases h2.1
            simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play Y7 s v a h1.2])
        have hnp' : ∀ a, y7IsPool a = true → isLegal Y7 (play Y7 s v) a = false := fun a ha => by
          have h := hnp a ha; unfold isLegal at h ⊢
          have hf : isForb Y7 s a = true := by cases h0 : isForb Y7 s a <;> simp [h0] at h ⊢
          simp [isForb_mono_play Y7 s v a hf]
        exact ih (play Y7 s v) (!turn) (by have := unplayedCount_play_lt (G := Y7) ((isLegal_iff _ _ _).mp hv).1; omega) hnp' (by omega)
      by_cases hex : ∃ v : Fin 7, isLegal Y7 s v = true
      · obtain ⟨v0, hv0⟩ := hex
        cases turn with
        | true =>
          obtain ⟨M', hdl', hb'⟩ := hstep v0 hv0
          have := countSet_play_eq_succ (G := Y7) ((isLegal_iff _ _ _).mp hv0).1
          exact ⟨M' + 1, DomLimits.dom v0 hv0 hdl', by omega⟩
        | false =>
          obtain ⟨M0, _, hb0⟩ := hstep v0 hv0
          have := countSet_play_eq_succ (G := Y7) ((isLegal_iff _ _ _).mp hv0).1
          let M := 6 - (countSet s.played + 1)
          refine ⟨M + 1, DomLimits.stal (fun v hv => ?_), by omega⟩
          obtain ⟨Mv, hdlv, hbv⟩ := hstep v hv
          have := countSet_play_eq_succ (G := Y7) ((isLegal_iff _ _ _).mp hv).1
          exact DomLimits.mono (by omega) hdlv
      · refine ⟨0, DomLimits.term (fun v => by cases hv : isLegal Y7 s v; rfl; exact absurd ⟨v, hv⟩ hex),
          by have := hfp_le s; have := countSet_add_unplayedCount s; omega⟩
  intro u; induction u with
  | zero =>
    intro s turn l hu _ hl hinv
    have hterm : ∀ v : Fin 7, isLegal Y7 s v = false := by
      intro v; cases hv : isLegal Y7 s v; rfl
      have := unplayedCount_play_lt (G := Y7) ((isLegal_iff _ _ _).mp hv).1; omega
    have := hpart s (fun a _ => hterm a); have := b2n_le_one (s.played 0); have := hfp_le s; have := countSet_add_unplayedCount s
    exact ⟨0, DomLimits.term hterm, by omega⟩
  | succ u' ih =>
    intro s turn l hu hwf hl hinv
    cases turn with
    | false =>
      by_cases hex : ∃ v : Fin 7, isLegal Y7 s v = true
      · have hstep : ∀ v : Fin 7, isLegal Y7 s v = true →
            ∃ M', DomLimits Y7 (play Y7 s v) true M' ∧ countSet (play Y7 s v).played + M' ≤ 6 := by
          intro v hv
          have hfp : y7PoolF s ≤ y7PoolF (play Y7 s v) :=
            countSet_mono (fun a ha => by
              have h1 := Bool.and_eq_true _ _ |>.mp ha; have h2 := Bool.and_eq_true _ _ |>.mp h1.1
              have hne : a ≠ v := fun he => by subst he; unfold isLegal at hv; simp [h1.2] at hv
              simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play Y7 s v a h1.2])
          have hpp : y7PoolP (play Y7 s v) ≤ y7PoolP s + 1 := by
            have haux : ∀ xs : List (Fin 7), xs.Nodup →
                (xs.filter fun a => y7IsPool a && (play Y7 s v).played a).length ≤
                (xs.filter fun a => y7IsPool a && s.played a).length + 1 := by
              intro xs hnd; induction xs with
              | nil => simp
              | cons a as ihx =>
                have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd; simp only [List.filter_cons]
                by_cases he : a = v
                · subst he
                  have hf : as.filter (fun x => y7IsPool x && (play Y7 s a).played x) =
                      as.filter (fun x => y7IsPool x && s.played x) :=
                    List.filter_congr fun x hx => by rw [play_played_other _ _ (fun h => ha (by rwa [← h]))]
                  rw [hf]; cases y7IsPool a <;> cases s.played a <;> simp [play_played_self]
                · rw [play_played_other _ _ he]; have := ihx hnd'; cases y7IsPool a <;> cases s.played a <;> simp <;> omega
            exact haux (List.finRange 7) (List.nodup_finRange 7)
          have hr : b2n (s.played 0) ≤ b2n ((play Y7 s v).played 0) := by
            unfold b2n; cases h0 : s.played 0; simp; simp [play_played_mono Y7 s v 0 h0]
          have := unplayedCount_play_lt (G := Y7) ((isLegal_iff _ _ _).mp hv).1
          exact ih (play Y7 s v) true l (by omega) (wellFormed_play hwf v) (by omega) (by simp at hinv ⊢; omega)
        obtain ⟨v0, hv0⟩ := hex
        obtain ⟨M0, _, hb0⟩ := hstep v0 hv0
        have := countSet_play_eq_succ (G := Y7) ((isLegal_iff _ _ _).mp hv0).1
        let M := 6 - (countSet s.played + 1)
        refine ⟨M + 1, DomLimits.stal (fun v hv => ?_), by omega⟩
        obtain ⟨Mv, hdlv, hbv⟩ := hstep v hv
        have := countSet_play_eq_succ (G := Y7) ((isLegal_iff _ _ _).mp hv).1
        exact DomLimits.mono (by omega) hdlv
      · have hterm : ∀ v : Fin 7, isLegal Y7 s v = false := by
          intro v; cases hv : isLegal Y7 s v; rfl; exact absurd ⟨v, hv⟩ hex
        have := hpart s (fun a _ => hterm a); have := b2n_le_one (s.played 0)
        have := hfp_le s; have := countSet_add_unplayedCount s
        exact ⟨0, DomLimits.term hterm, by omega⟩
    | true =>
      by_cases hr : isLegal Y7 s 0 = true
      · have hrp := ((isLegal_iff _ _ _).mp hr).1
        have hpp : y7PoolP (play Y7 s 0) = y7PoolP s := by
          unfold y7PoolP countSet; congr 1; apply List.filter_congr; intro a _
          by_cases he : a = 0
          · subst he; simp [y7IsPool]
          · rw [play_played_other _ _ he]
        have hfp : y7PoolF s ≤ y7PoolF (play Y7 s 0) :=
          countSet_mono (fun a ha => by
            have h1 := Bool.and_eq_true _ _ |>.mp ha; have h2 := Bool.and_eq_true _ _ |>.mp h1.1
            have hne : a ≠ 0 := fun he => by subst he; simp [y7IsPool] at h2
            simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play Y7 s 0 a h1.2])
        have hr1 : b2n (s.played 0) + 1 = b2n ((play Y7 s 0).played 0) := by
          unfold b2n; rw [hrp, play_played_self]; rfl
        have := unplayedCount_play_lt (G := Y7) hrp
        have := countSet_play_eq_succ (G := Y7) hrp
        obtain ⟨M', hdl', hb'⟩ := ih (play Y7 s 0) false l (by omega) (wellFormed_play hwf 0) (by omega) (by simp at hinv ⊢; omega)
        exact ⟨M' + 1, DomLimits.dom 0 hr hdl', by omega⟩
      · by_cases hpl : ∃ lp : Fin 7, y7IsPool lp = true ∧ isLegal Y7 s lp = true
        · obtain ⟨lp, hlp, hleg⟩ := hpl
          have hr_forb : isForb Y7 s 0 = true := by unfold isLegal at hr; cases h : isForb Y7 s 0 <;> simp [h] at hr ⊢
          let w : Fin 7 := ⟨lp.val - 1, by omega⟩
          have hw_adj : Y7.adj 0 w = true := y7_pool_adj_0 lp hlp
          have hwl_adj : Y7.adj w lp = true := y7_pool_adj_wl lp hlp
          have hw_m : s.marked w = true := by
            unfold isForb at hr_forb
            rcases Bool.or_eq_true _ _ |>.mp hr_forb with hp | hm
            · exact hwf 0 w hp hw_adj
            · have := List.all_eq_true.mp hm w (List.mem_finRange w)
              have hc : closedNbr Y7 0 w = true := by unfold closedNbr; simp [hw_adj]
              simp [hc] at this; exact this
          have hlp_um : s.played lp = false ∧ s.marked lp = false := by
            obtain ⟨hlp_u, v, hc, hum⟩ := (isLegal_iff _ _ _).mp hleg
            refine ⟨hlp_u, ?_⟩
            by_cases he : v = lp; subst he; exact hum
            have hv_w : v = w := y7_pool_cnbr lp v hlp he hc
            subst hv_w; rw [hw_m] at hum; cases hum
          have hw_u : s.played w = false := by
            cases hwp : s.played w; rfl; have := hwf w lp hwp hwl_adj; rw [hlp_um.2] at this; cases this
          have hw_leg : isLegal Y7 s w = true :=
            (isLegal_iff _ _ _).mpr ⟨hw_u, lp, by unfold closedNbr; simp [hwl_adj], hlp_um.2⟩
          have hw_np : y7IsPool w = false := y7_pool_np lp hlp
          have hlp_fa : isForb Y7 (play Y7 s w) lp = true := by
            unfold isForb; apply Bool.or_eq_true _ _ |>.mpr; right
            rw [List.all_eq_true]; intro v _
            cases hc : closedNbr Y7 lp v with
            | false => simp
            | true =>
              apply Bool.or_eq_true _ _ |>.mpr; right
              by_cases he : v = lp; subst he; exact play_marked_of_adj _ _ _ _ hwl_adj
              have hv_w : v = w := y7_pool_cnbr lp v hlp he hc
              subst hv_w; exact play_marked_mono _ _ _ _ hw_m
          have hfp_inc : y7PoolF s + 1 ≤ y7PoolF (play Y7 s w) :=
            countSet_strict_mono (fun a ha => by
              have h1 := Bool.and_eq_true _ _ |>.mp ha; have h2 := Bool.and_eq_true _ _ |>.mp h1.1
              have hne : a ≠ w := fun he => by subst he; rw [hw_np] at h2; cases h2.1
              simp [h2.1, play_played_other _ _ hne, h2.2, isForb_mono_play Y7 s w a h1.2]) (w := lp)
              (by unfold isLegal at hleg; cases hf : isForb Y7 s lp <;> simp [hf] at hleg ⊢)
              (by simp [hlp, play_played_other _ _ (show lp ≠ w by intro he; rw [he, hw_np] at hlp; cases hlp), hlp_um.1, hlp_fa])
          have hpp : y7PoolP (play Y7 s w) = y7PoolP s := by
            unfold y7PoolP countSet; congr 1; apply List.filter_congr; intro a _
            by_cases he : a = w; subst he; simp [hw_np]; rw [play_played_other _ _ he]
          have hr_eq : b2n ((play Y7 s w).played 0) = b2n (s.played 0) := by
            rw [play_played_other _ _ (y7_pool_ne0 lp hlp)]
          have := unplayedCount_play_lt (G := Y7) hw_u
          have := countSet_play_eq_succ (G := Y7) hw_u
          obtain ⟨M', hdl', hb'⟩ := ih (play Y7 s w) false (l + 1) (by omega) (wellFormed_play hwf w) (by omega) (by simp at hinv ⊢; omega)
          exact ⟨M' + 1, DomLimits.dom w hw_leg hdl', by omega⟩
        · have hnp : ∀ a : Fin 7, y7IsPool a = true → isLegal Y7 s a = false := fun a ha => by
            cases h : isLegal Y7 s a; rfl; exact absurd ⟨a, ha, h⟩ hpl
          have := hpart s hnp; have := b2n_le_one (s.played 0)
          exact hphase3 (u' + 1) s true hu hnp (by simp at hinv; omega)

theorem audit_Y7_gammaLg : gammaLg Y7 = 6 := by
  have hlo : 6 ≤ gammaLg Y7 := by
    have hsf := y7_staller 6 (initState emptySet) (wellFormed_init _ _) (fun _ _ h => by cases h)
      (fun _ => by unfold y7Blk b2n initState emptySet; decide)
      (by unfold y7Def y7Sup y7Done b2n initState emptySet; decide)
    exact StallerForces_le_gameVal hsf (by omega)
  have hhi : gammaLg Y7 ≤ 6 := by
    obtain ⟨M, hdl, hb⟩ := y7_dom_upper 0 (by omega) (unplayedCount (initState emptySet)) (initState emptySet) true 0
      rfl (wellFormed_init _ _) (by omega) (by unfold y7PoolP countSet initState emptySet; decide)
    have hz : countSet (initState (n := 7) emptySet).played = 0 := by unfold countSet initState emptySet; decide
    exact Nat.le_trans (gameVal_le_DomLimits hdl) (by omega)
  exact Nat.le_antisymm hhi hlo

theorem audit_Y7_gammaLg' : gammaLg' Y7 = 6 := by
  have hlo : 6 ≤ gammaLg' Y7 := by
    have hleg : isLegal Y7 (initState emptySet) 2 = true :=
      y7_isLegal_y (initState emptySet) (fun _ _ h => by cases h) 0 rfl (Or.inl rfl)
    have ⟨hwf1, hnr1⟩ := y7_wf_nonroot (initState emptySet) (wellFormed_init _ _) (fun _ _ h => by cases h) 2
    have hsf := y7_staller 5 (play Y7 (initState emptySet) 2) hwf1 hnr1
      (fun _ => by unfold y7Blk b2n play initState emptySet; decide)
      (by unfold y7Def y7Sup y7Done b2n play initState emptySet; decide)
    exact StallerForces_le_gameVal (StallerForces.stal 2 hleg hsf) (by omega)
  have hhi : gammaLg' Y7 ≤ 6 := by
    obtain ⟨M, hdl, hb⟩ := y7_dom_upper 1 (by omega) (unplayedCount (initState emptySet)) (initState emptySet) false 0
      rfl (wellFormed_init _ _) (by omega) (by unfold y7PoolP countSet initState emptySet; decide)
    have hz : countSet (initState (n := 7) emptySet).played = 0 := by unfold countSet initState emptySet; decide
    exact Nat.le_trans (gameVal_le_DomLimits hdl) (by omega)
  exact Nat.le_antisymm hhi hlo

end AuditLDomGame

#print axioms LDomGame.exact_gammaLg_XH
#print axioms LDomGame.exact_gammaLg'_XH
#print axioms LDomGame.not_conjecture_6_7_connected_tree
#print axioms LDomGame.infinite_connected_tree_19_22
#print axioms LDomGame.infinite_disconnected_19_22
#print axioms LDomGame.refutes_additive_constant
#print axioms AuditLDomGame.audit_exact_gammaLg_XH
#print axioms AuditLDomGame.audit_exact_gammaLg'_XH
#print axioms AuditLDomGame.audit_not_conjecture_6_7_connected_tree
#print axioms AuditLDomGame.audit_infinite_connected_tree_19_22
#print axioms AuditLDomGame.audit_K2_gammaLg
#print axioms AuditLDomGame.audit_P4_gammaLg
#print axioms AuditLDomGame.audit_Y7_gammaLg
#print axioms AuditLDomGame.audit_Y7_gammaLg'
