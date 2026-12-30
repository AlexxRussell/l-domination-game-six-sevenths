module

/-!
# L-Domination Game Definitions and Core Lemmas (Pure `Init`, Lean 4.37.1)

Matches the exact L-domination game rule of Bresar et al. (`arXiv:1807.02695`, p. 2 (iv), p. 5 eq. (3)):
- State `s = (P, M)` records played vertices `P` and marked vertices `M` (`A ⊆ M` initially).
- Forbidden set: `F(P, M) = P ∪ {v ∈ V(G) : N[v] ⊆ M}` (closed neighborhood test).
- Move `v` is legal iff `v ∉ F(P, M)`.
- Playing `v` transitions to `(P ∪ {v}, M ∪ N(v))` (open neighborhood marking).
- Dominator minimizes and Staller maximizes total moves until no legal move remains.
-/

@[expose] public section

namespace LDomGame

/-- Finite simple graph on `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

/-- Subset of `Fin n` represented as its indicator function. -/
abbrev VSet (n : Nat) := Fin n → Bool

def emptySet {n : Nat} : VSet n := fun _ => false

/-- Game position `(P, M)`: `played` vertices and `marked` vertices. -/
structure State (n : Nat) where
  played : VSet n
  marked : VSet n

def initState {n : Nat} (A : VSet n) : State n :=
  { played := emptySet, marked := A }

def closedNbr {n : Nat} (G : Graph n) (v u : Fin n) : Bool :=
  (u == v) || G.adj v u

theorem closedNbr_self {n : Nat} (G : Graph n) (v : Fin n) :
    closedNbr G v v = true := by
  simp [closedNbr]

/-- Forbidden predicate `v ∈ P ∪ {w : N[w] ⊆ M}`. -/
def isForb {n : Nat} (G : Graph n) (s : State n) (v : Fin n) : Bool :=
  s.played v || (List.finRange n).all fun u => !closedNbr G v u || s.marked u

/-- Legal move predicate `v ∉ F(P, M)`. -/
def isLegal {n : Nat} (G : Graph n) (s : State n) (v : Fin n) : Bool :=
  !isForb G s v

theorem isLegal_iff {n : Nat} (G : Graph n) (s : State n) (v : Fin n) :
    isLegal G s v = true ↔
      s.played v = false ∧ ∃ u : Fin n, closedNbr G v u = true ∧ s.marked u = false := by
  unfold isLegal isForb
  constructor
  · intro h
    cases hp : s.played v with
    | true => simp [hp] at h
    | false =>
      simp only [hp, Bool.false_or, Bool.not_eq_true'] at h
      refine ⟨rfl, ?_⟩
      apply Classical.byContradiction
      intro hall
      have hall' : ((List.finRange n).all fun u => !closedNbr G v u || s.marked u) = true := by
        rw [List.all_eq_true]; intro u _
        cases hc : closedNbr G v u with
        | false => simp
        | true =>
          cases hm : s.marked u with
          | true => simp
          | false => exact absurd ⟨u, hc, hm⟩ hall
      rw [hall'] at h; cases h
  · rintro ⟨hp, u, hc, hm⟩
    simp only [hp, Bool.false_or, Bool.not_eq_true']
    cases ha : (List.finRange n).all (fun w => !closedNbr G v w || s.marked w) with
    | false => rfl
    | true =>
      have hu := List.all_eq_true.mp ha u (List.mem_finRange u)
      simp [hc, hm] at hu

/-- Update position after playing `v`: add `v` to `P` and open neighborhood `N(v)` to `M`. -/
def play {n : Nat} (G : Graph n) (s : State n) (v : Fin n) : State n :=
  { played := fun u => s.played u || (u == v)
    marked := fun u => s.marked u || G.adj v u }

theorem play_played_self {n : Nat} (G : Graph n) (s : State n) (v : Fin n) :
    (play G s v).played v = true := by
  unfold play; simp

theorem play_played_mono {n : Nat} (G : Graph n) (s : State n) (v u : Fin n)
    (h : s.played u = true) : (play G s v).played u = true := by
  unfold play; simp [h]

theorem play_marked_mono {n : Nat} (G : Graph n) (s : State n) (v u : Fin n)
    (h : s.marked u = true) : (play G s v).marked u = true := by
  unfold play; simp [h]

theorem play_marked_of_adj {n : Nat} (G : Graph n) (s : State n) (v u : Fin n)
    (h : G.adj v u = true) : (play G s v).marked u = true := by
  unfold play; simp [h]

theorem play_played_other {n : Nat} (G : Graph n) (s : State n) {v u : Fin n}
    (hne : u ≠ v) : (play G s v).played u = s.played u := by
  unfold play
  have hb : (u == v) = false := by
    cases h : (u == v); rfl; exact absurd (beq_iff_eq.mp h) hne
  simp [hb]

theorem isForb_mono_play {n : Nat} (G : Graph n) (s : State n) (v w : Fin n)
    (h : isForb G s w = true) : isForb G (play G s v) w = true := by
  unfold isForb at h ⊢
  rcases Bool.or_eq_true _ _ |>.mp h with hp | hm
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (play_played_mono G s v w hp))
  · apply Bool.or_eq_true _ _ |>.mpr; right
    rw [List.all_eq_true] at hm ⊢
    intro u hu
    rcases Bool.or_eq_true _ _ |>.mp (hm u hu) with hc | hmu
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hc)
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (play_marked_mono G s v u hmu))

def legalMoves {n : Nat} (G : Graph n) (s : State n) : List (Fin n) :=
  (List.finRange n).filter (isLegal G s)

theorem mem_legalMoves_iff {n : Nat} (G : Graph n) (s : State n) (v : Fin n) :
    v ∈ legalMoves G s ↔ isLegal G s v = true := by
  unfold legalMoves; rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange v, h⟩⟩

def minList (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => minList (Nat.min a b) bs

def maxList (a : Nat) : List Nat → Nat
  | [] => a
  | b :: bs => maxList (Nat.max a b) bs

theorem le_minList {a : Nat} {xs : List Nat} {m : Nat}
    (ha : m ≤ a) (hxs : ∀ x ∈ xs, m ≤ x) : m ≤ minList a xs := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    exact ih (Nat.le_min.mpr ⟨ha, hxs b List.mem_cons_self⟩)
      (fun x hx => hxs x (List.mem_cons_of_mem b hx))

theorem minList_le_head {a : Nat} {xs : List Nat} : minList a xs ≤ a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih => exact Nat.le_trans (@ih (Nat.min a b)) (Nat.min_le_left a b)

theorem minList_le_mem {a : Nat} {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    minList a xs ≤ x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (@minList_le_head (Nat.min a x) bs) (Nat.min_le_right a x)
    | inr h => exact ih h

theorem le_maxList_head {a : Nat} {xs : List Nat} : a ≤ maxList a xs := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih => exact Nat.le_trans (Nat.le_max_left a b) ih

theorem le_maxList_mem {a : Nat} {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ maxList a xs := by
  induction xs generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Nat.le_trans (Nat.le_max_right a x) le_maxList_head
    | inr h => exact ih h

theorem maxList_le {a : Nat} {xs : List Nat} {M : Nat}
    (ha : a ≤ M) (hxs : ∀ x ∈ xs, x ≤ M) : maxList a xs ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    exact ih (Nat.max_le.mpr ⟨ha, hxs b List.mem_cons_self⟩)
      (fun x hx => hxs x (List.mem_cons_of_mem b hx))

/-- Exact L-domination game value with fuel `k`. -/
def gameVal {n : Nat} (G : Graph n) : Nat → Bool → State n → Nat
  | 0, _, _ => 0
  | k + 1, dominatorTurn, s =>
    match legalMoves G s with
    | [] => 0
    | v0 :: vs =>
      let v0val := gameVal G k (!dominatorTurn) (play G s v0)
      let vals := vs.map fun v => gameVal G k (!dominatorTurn) (play G s v)
      1 + if dominatorTurn then minList v0val vals else maxList v0val vals

def gammaLgPre {n : Nat} (G : Graph n) (A : VSet n) : Nat :=
  gameVal G n true (initState A)

def gammaLgPre' {n : Nat} (G : Graph n) (A : VSet n) : Nat :=
  gameVal G n false (initState A)

def gammaLg {n : Nat} (G : Graph n) : Nat :=
  gammaLgPre G emptySet

def gammaLg' {n : Nat} (G : Graph n) : Nat :=
  gammaLgPre' G emptySet

/-- Graph predicates. -/
def IsolateFree {n : Nat} (G : Graph n) : Prop :=
  ∀ v : Fin n, ∃ u : Fin n, G.adj v u = true

inductive Reach {n : Nat} (G : Graph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reach G v v
  | step {u v w : Fin n} : G.adj u v = true → Reach G v w → Reach G u w

theorem Reach.trans {n : Nat} {G : Graph n} {u v w : Fin n}
    (h1 : Reach G u v) (h2 : Reach G v w) : Reach G u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact Reach.step hadj (ih h2)

theorem Reach.symm {n : Nat} {G : Graph n} {u v : Fin n} (h : Reach G u v) : Reach G v u := by
  induction h with
  | refl v => exact Reach.refl v
  | step hadj _ ih =>
    apply ih.trans
    exact Reach.step (by rw [G.symm]; exact hadj) (Reach.refl _)

def IsConnected {n : Nat} (G : Graph n) : Prop :=
  ∀ u v : Fin n, Reach G u v

def edgeCount {n : Nat} (G : Graph n) : Nat :=
  ((List.finRange n).map fun u =>
    ((List.finRange n).filter fun v => (u.val < v.val) && G.adj u v).length).sum

/-- A finite graph on `n >= 1` vertices is a tree iff it is connected and has `n - 1` edges. -/
def IsTree {n : Nat} (G : Graph n) : Prop :=
  IsConnected G ∧ edgeCount G + 1 = n

/-- Reachable state invariant: whenever `u` is played, every neighbor `w` of `u` is marked. -/
def WellFormed {n : Nat} (G : Graph n) (s : State n) : Prop :=
  ∀ u w : Fin n, s.played u = true → G.adj u w = true → s.marked w = true

theorem wellFormed_init {n : Nat} (G : Graph n) (A : VSet n) :
    WellFormed G (initState A) := by
  intro _ _ h; cases h

theorem wellFormed_play {n : Nat} {G : Graph n} {s : State n} (hwf : WellFormed G s) (v : Fin n) :
    WellFormed G (play G s v) := by
  intro u w hp hadj
  unfold play at hp ⊢
  rcases Bool.or_eq_true _ _ |>.mp hp with h1 | h2
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (hwf u w h1 hadj))
  · have he := beq_iff_eq.mp h2; subst he
    exact Bool.or_eq_true _ _ |>.mpr (Or.inr hadj)

theorem all_marked_of_wf_terminal {n : Nat} {G : Graph n} (hiso : IsolateFree G)
    {s : State n} (hwf : WellFormed G s) (hterm : ∀ v : Fin n, isLegal G s v = false) :
    ∀ u : Fin n, s.marked u = true := by
  intro u
  cases hu : s.marked u with
  | true => rfl
  | false =>
    exfalso
    rcases hiso u with ⟨w, hadj⟩
    cases hp : s.played w with
    | true =>
      have := hwf w u hp (by rw [G.symm]; exact hadj)
      rw [this] at hu; cases hu
    | false =>
      have hleg : isLegal G s w = true :=
        (isLegal_iff G s w).mpr ⟨hp, u, by unfold closedNbr; rw [G.symm]; simp [hadj], hu⟩
      rw [hterm w] at hleg; cases hleg

/-! ## Inductive Game Bounds (`StallerForces` and `DomLimits`) -/

def countSet {n : Nat} (S : VSet n) : Nat :=
  ((List.finRange n).filter S).length

def unplayedCount {n : Nat} (s : State n) : Nat :=
  ((List.finRange n).filter fun v => !s.played v).length

theorem unplayedCount_play_lt {n : Nat} {G : Graph n} {s : State n} {v : Fin n}
    (hp : s.played v = false) :
    unplayedCount (play G s v) + 1 = unplayedCount s := by
  unfold unplayedCount
  have aux : ∀ xs : List (Fin n), xs.Nodup → v ∈ xs →
      (xs.filter fun u => !(play G s v).played u).length + 1 =
      (xs.filter fun u => !s.played u).length := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl h =>
        subst h
        have hfilt : as.filter (fun u => !(play G s v).played u) =
            as.filter (fun u => !s.played u) := by
          apply List.filter_congr; intro u hu
          rw [play_played_other G s (fun he => by rw [he] at hu; exact ha hu)]
        simp only [List.filter_cons, play_played_self, hp, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [hfilt]
      | inr h =>
        have hne : a ≠ v := fun he => ha (he ▸ h)
        simp only [List.filter_cons, play_played_other G s hne]
        have := ih hnd' h
        cases s.played a <;> simp <;> omega
  exact aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)

theorem unplayedCount_le {n : Nat} (s : State n) : unplayedCount s ≤ n := by
  unfold unplayedCount
  have h1 := List.length_filter_le (fun v => !s.played v) (List.finRange n)
  rw [List.length_finRange] at h1; exact h1

theorem countSet_mono {n : Nat} {S1 S2 : VSet n}
    (h : ∀ v : Fin n, S1 v = true → S2 v = true) :
    countSet S1 ≤ countSet S2 := by
  unfold countSet
  have aux : ∀ xs : List (Fin n),
      (xs.filter S1).length ≤ (xs.filter S2).length := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons a as ih =>
      simp only [List.filter_cons]
      cases h1 : S1 a with
      | false =>
        cases h2 : S2 a <;> simp <;> omega
      | true =>
        rw [h a h1]; simp; omega
  exact aux (List.finRange n)

theorem countSet_strict_mono {n : Nat} {S1 S2 : VSet n} {w : Fin n}
    (h : ∀ v : Fin n, S1 v = true → S2 v = true)
    (hw1 : S1 w = false) (hw2 : S2 w = true) :
    countSet S1 + 1 ≤ countSet S2 := by
  unfold countSet
  have aux : ∀ xs : List (Fin n), w ∈ xs →
      (xs.filter S1).length + 1 ≤ (xs.filter S2).length := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      cases List.mem_cons.mp hmem with
      | inl he =>
        subst he
        simp only [List.filter_cons, hw1, hw2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hsub : (as.filter S1).length ≤ (as.filter S2).length := by
          clear hmem ih
          induction as with
          | nil => exact Nat.le_refl 0
          | cons b bs ihb =>
            simp only [List.filter_cons]
            cases hb1 : S1 b with
            | false =>
              cases S2 b with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ihb
              | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; exact Nat.le_trans ihb (Nat.le_succ _)
            | true =>
              rw [h b hb1]; simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ihb
        omega
      | inr hm =>
        have ih' := ih hm
        simp only [List.filter_cons]
        cases h1 : S1 a with
        | false => cases S2 a <;> simp <;> omega
        | true => rw [h a h1]; simp; omega
  exact aux (List.finRange n) (List.mem_finRange w)

theorem countSet_play_eq_succ {n : Nat} {G : Graph n} {s : State n} {v : Fin n}
    (hp : s.played v = false) :
    countSet (play G s v).played = countSet s.played + 1 := by
  unfold countSet
  have aux : ∀ xs : List (Fin n), xs.Nodup → v ∈ xs →
      (xs.filter (play G s v).played).length = (xs.filter s.played).length + 1 := by
    intro xs hnd hmem
    induction xs with
    | nil => cases hmem
    | cons a as ih =>
      have ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
      cases List.mem_cons.mp hmem with
      | inl he =>
        subst he
        have hfilt : as.filter (play G s v).played = as.filter s.played := by
          apply List.filter_congr; intro u hu
          rw [play_played_other G s (fun h => by rw [h] at hu; exact ha hu)]
        simp only [List.filter_cons, play_played_self, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        rw [hfilt]
      | inr hm =>
        have hne : a ≠ v := fun he => ha (he ▸ hm)
        simp only [List.filter_cons, play_played_other G s hne]
        have := ih hnd' hm
        cases s.played a <;> simp <;> omega
  exact aux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)

theorem countSet_add_unplayedCount {n : Nat} (s : State n) :
    countSet s.played + unplayedCount s = n := by
  unfold countSet unplayedCount
  have aux : ∀ xs : List (Fin n),
      (xs.filter s.played).length + (xs.filter fun v => !s.played v).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases s.played a <;> simp <;> omega
  have := aux (List.finRange n)
  rw [List.length_finRange] at this; exact this

/-- `StallerForces G s turn m`: Staller forces at least `m` more moves from `(s, turn)`. -/
inductive StallerForces {n : Nat} (G : Graph n) : State n → Bool → Nat → Prop where
  | zero (s : State n) (t : Bool) : StallerForces G s t 0
  | dom {s : State n} {m : Nat}
      (hex : ∃ v : Fin n, isLegal G s v = true)
      (hrep : ∀ v : Fin n, isLegal G s v = true → StallerForces G (play G s v) false m) :
      StallerForces G s true (m + 1)
  | stal {s : State n} {m : Nat}
      (v : Fin n) (hleg : isLegal G s v = true)
      (hnext : StallerForces G (play G s v) true m) :
      StallerForces G s false (m + 1)

theorem StallerForces.mono {n : Nat} {G : Graph n} :
    ∀ {s : State n} {t : Bool} {m1 m2 : Nat},
      m1 ≤ m2 → StallerForces G s t m2 → StallerForces G s t m1 := by
  intro s t m1 m2 hle hsf
  induction hsf generalizing m1 with
  | zero s t =>
    have h0 : m1 = 0 := Nat.le_zero.mp hle
    subst h0; exact StallerForces.zero s t
  | dom hex _ ih =>
    cases m1 with
    | zero => exact StallerForces.zero _ _
    | succ k => exact StallerForces.dom hex (fun v hv => ih v hv (by omega))
  | stal v hv _ ih =>
    cases m1 with
    | zero => exact StallerForces.zero _ _
    | succ k => exact StallerForces.stal v hv (ih (by omega))

theorem StallerForces_le_gameVal {n : Nat} {G : Graph n} :
    ∀ {s : State n} {t : Bool} {m k : Nat},
      StallerForces G s t m → m ≤ k → m ≤ gameVal G k t s := by
  intro s t m k hsf hmk
  induction hsf generalizing k with
  | zero _ _ => exact Nat.zero_le _
  | @dom s m hex _ ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold gameVal
      rcases hex with ⟨v0, hv0⟩
      have hmem0 : v0 ∈ legalMoves G s := (mem_legalMoves_iff G s v0).mpr hv0
      cases hlm : legalMoves G s with
      | nil => rw [hlm] at hmem0; cases hmem0
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        apply le_minList
        · exact ih w ((mem_legalMoves_iff G s w).mp (by rw [hlm]; exact List.mem_cons_self)) (by omega)
        · intro x hx
          rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
          exact ih v ((mem_legalMoves_iff G s v).mp (by rw [hlm]; exact List.mem_cons_of_mem w hv)) (by omega)
  | @stal s m v0 hv0 _ ih =>
    cases k with
    | zero => omega
    | succ k' =>
      unfold gameVal
      have hmem0 : v0 ∈ legalMoves G s := (mem_legalMoves_iff G s v0).mpr hv0
      cases hlm : legalMoves G s with
      | nil => rw [hlm] at hmem0; cases hmem0
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        have hstep : m ≤ gameVal G k' true (play G s v0) := ih (by omega)
        rw [hlm] at hmem0
        cases List.mem_cons.mp hmem0 with
        | inl h => subst h; exact Nat.le_trans hstep le_maxList_head
        | inr h => exact Nat.le_trans hstep (le_maxList_mem (List.mem_map_of_mem h))

/-- `DomLimits G s turn M`: Dominator limits remaining moves to at most `M` from `(s, turn)`. -/
inductive DomLimits {n : Nat} (G : Graph n) : State n → Bool → Nat → Prop where
  | term {s : State n} {t : Bool} {M : Nat}
      (hterm : ∀ v : Fin n, isLegal G s v = false) : DomLimits G s t M
  | dom {s : State n} {M : Nat}
      (v : Fin n) (hleg : isLegal G s v = true)
      (hnext : DomLimits G (play G s v) false M) : DomLimits G s true (M + 1)
  | stal {s : State n} {M : Nat}
      (hrep : ∀ v : Fin n, isLegal G s v = true → DomLimits G (play G s v) true M) :
      DomLimits G s false (M + 1)

theorem DomLimits.mono {n : Nat} {G : Graph n} :
    ∀ {s : State n} {t : Bool} {M1 M2 : Nat},
      M1 ≤ M2 → DomLimits G s t M1 → DomLimits G s t M2 := by
  intro s t M1 M2 hle hdl
  induction hdl generalizing M2 with
  | term hterm => exact DomLimits.term hterm
  | dom v hv _ ih =>
    cases M2 with
    | zero => omega
    | succ k => exact DomLimits.dom v hv (ih (by omega))
  | stal _ ih =>
    cases M2 with
    | zero => omega
    | succ k => exact DomLimits.stal (fun v hv => ih v hv (by omega))

theorem gameVal_le_DomLimits {n : Nat} {G : Graph n} :
    ∀ {s : State n} {t : Bool} {M k : Nat},
      DomLimits G s t M → gameVal G k t s ≤ M := by
  intro s t M k hdl
  induction hdl generalizing k with
  | @term s t M hterm =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      unfold gameVal
      cases hlm : legalMoves G s with
      | nil => exact Nat.zero_le _
      | cons w _ =>
        have hw := (mem_legalMoves_iff G s w).mp (by rw [hlm]; exact List.mem_cons_self)
        rw [hterm w] at hw; cases hw
  | @dom s M v0 hv0 _ ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      unfold gameVal
      have hmem0 : v0 ∈ legalMoves G s := (mem_legalMoves_iff G s v0).mpr hv0
      cases hlm : legalMoves G s with
      | nil => exact Nat.zero_le _
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        have hstep : gameVal G k' false (play G s v0) ≤ M := ih
        rw [hlm] at hmem0
        cases List.mem_cons.mp hmem0 with
        | inl h => subst h; exact Nat.le_trans minList_le_head hstep
        | inr h => exact Nat.le_trans (minList_le_mem (List.mem_map_of_mem h)) hstep
  | @stal s M _ ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      unfold gameVal
      cases hlm : legalMoves G s with
      | nil => exact Nat.zero_le _
      | cons w ws =>
        dsimp only
        rw [Nat.add_comm 1]
        apply Nat.succ_le_succ
        apply maxList_le
        · exact ih w ((mem_legalMoves_iff G s w).mp (by rw [hlm]; exact List.mem_cons_self))
        · intro x hx
          rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
          exact ih v ((mem_legalMoves_iff G s v).mp (by rw [hlm]; exact List.mem_cons_of_mem w hv))

/-- **Continuation Principle** (`arXiv:1807.02695`, Theorem 2.1(iii)):
    if `M2 ⊆ M1` and `F2 ⊆ F1`, then `gameVal G k t s1 ≤ gameVal G k t s2`. -/
def domOrder {n : Nat} (G : Graph n) (s1 s2 : State n) : Prop :=
  (∀ u, s2.marked u = true → s1.marked u = true) ∧
  (∀ v, isForb G s2 v = true → isForb G s1 v = true)

theorem domOrder_play {n : Nat} (G : Graph n) {s1 s2 : State n}
    (h : domOrder G s1 s2) (v : Fin n) :
    domOrder G (play G s1 v) (play G s2 v) := by
  constructor
  · intro u hu
    unfold play at hu ⊢
    rcases Bool.or_eq_true _ _ |>.mp hu with h1 | h2
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (h.1 u h1))
    · exact Bool.or_eq_true _ _ |>.mpr (Or.inr h2)
  · intro w hw
    unfold isForb at hw ⊢
    rcases Bool.or_eq_true _ _ |>.mp hw with hp | hm
    · unfold play at hp
      rcases Bool.or_eq_true _ _ |>.mp hp with hp2 | heq
      · have hf2 : isForb G s2 w = true := by unfold isForb; simp [hp2]
        have hf1 := h.2 w hf2
        unfold isForb at hf1
        rcases Bool.or_eq_true _ _ |>.mp hf1 with hp1 | hm1
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (play_played_mono G s1 v w hp1))
        · apply Bool.or_eq_true _ _ |>.mpr; right
          rw [List.all_eq_true] at hm1 ⊢; intro u hu
          rcases Bool.or_eq_true _ _ |>.mp (hm1 u hu) with hc | hmu
          · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hc)
          · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (play_marked_mono G s1 v u hmu))
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (by unfold play; simp [heq]))
    · apply Bool.or_eq_true _ _ |>.mpr; right
      rw [List.all_eq_true] at hm ⊢; intro u hu
      rcases Bool.or_eq_true _ _ |>.mp (hm u hu) with hc | hmu
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hc)
      · unfold play at hmu
        rcases Bool.or_eq_true _ _ |>.mp hmu with hm2 | hadj
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (play_marked_mono G s1 v u (h.1 u hm2)))
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (play_marked_of_adj G s1 v u hadj))

/-- Well-formed Continuation Principle for `StallerForces` (exact Theorem 2.1(iii)). -/
theorem continuation_stallerForces {n : Nat} {G : Graph n} :
    ∀ {s1 s2 : State n} {t : Bool} {m : Nat},
      WellFormed G s2 → domOrder G s2 s1 → StallerForces G s2 t m → StallerForces G s1 t m := by
  intro s1 s2 t m hwf hord hsf
  induction hsf generalizing s1 with
  | zero _ _ => exact StallerForces.zero s1 _
  | @dom s2 m hex _ ih =>
    rcases hex with ⟨v0, hv0⟩
    have hv0_1 : isLegal G s1 v0 = true := by
      unfold isLegal at hv0 ⊢
      cases hf : isForb G s1 v0 with
      | false => rfl
      | true => have := hord.2 v0 hf; simp [this] at hv0
    refine StallerForces.dom ⟨v0, hv0_1⟩ ?_
    intro v hv1
    cases hf2 : isForb G s2 v with
    | false =>
      have hv2 : isLegal G s2 v = true := by unfold isLegal; simp [hf2]
      exact ih v hv2 (wellFormed_play hwf v) (domOrder_play G hord v)
    | true =>
      -- `v` is already forbidden in `s2`; since `WellFormed G s2`, `N(v) ⊆ M2`!
      have hnv : ∀ u, G.adj v u = true → s2.marked u = true := by
        intro u hadj
        unfold isForb at hf2
        rcases Bool.or_eq_true _ _ |>.mp hf2 with hp | hm
        · exact hwf v u hp hadj
        · have := List.all_eq_true.mp hm u (List.mem_finRange u)
          have hc : closedNbr G v u = true := by unfold closedNbr; simp [hadj]
          simp [hc] at this; exact this
      have hord_next : domOrder G (play G s2 v0) (play G s1 v) := by
        constructor
        · intro u hu
          unfold play at hu
          rcases Bool.or_eq_true _ _ |>.mp hu with hm1 | hadj
          · exact play_marked_mono G s2 v0 u (hord.1 u hm1)
          · exact play_marked_mono G s2 v0 u (hnv u hadj)
        · intro x hx
          unfold isForb at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with hp | hm
          · unfold play at hp
            rcases Bool.or_eq_true _ _ |>.mp hp with hp1 | heq
            · exact isForb_mono_play G s2 v0 x (hord.2 x (by unfold isForb; simp [hp1]))
            · have he := beq_iff_eq.mp heq; subst he
              exact isForb_mono_play G s2 v0 x hf2
          · apply isForb_mono_play G s2 v0 x
            unfold isForb; apply Bool.or_eq_true _ _ |>.mpr; right
            rw [List.all_eq_true] at hm ⊢; intro u hu
            rcases Bool.or_eq_true _ _ |>.mp (hm u hu) with hc | hmu
            · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hc)
            · unfold play at hmu
              rcases Bool.or_eq_true _ _ |>.mp hmu with hm1 | hadj
              · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hord.1 u hm1))
              · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hnv u hadj))
      exact ih v0 hv0 (wellFormed_play hwf v0) hord_next
  | @stal s2 m v hv _ ih =>
    have hv1 : isLegal G s1 v = true := by
      unfold isLegal at hv ⊢
      cases hf : isForb G s1 v with
      | false => rfl
      | true => have := hord.2 v hf; simp [this] at hv
    exact StallerForces.stal v hv1 (ih (wellFormed_play hwf v) (domOrder_play G hord v))

/-- Corollary: adding premarks `A1 ⊆ A2` cannot increase `StallerForces`. -/
theorem premark_mono_stallerForces {n : Nat} {G : Graph n} {A1 A2 : VSet n} {t : Bool} {m : Nat}
    (hsub : ∀ u, A1 u = true → A2 u = true)
    (hsf : StallerForces G (initState A2) t m) :
    StallerForces G (initState A1) t m := by
  refine continuation_stallerForces (wellFormed_init G A2) ?_ hsf
  constructor
  · exact hsub
  · intro v hv
    unfold isForb initState at hv ⊢
    rcases Bool.or_eq_true _ _ |>.mp hv with hp | hm
    · exact absurd hp (by cases hp)
    · apply Bool.or_eq_true _ _ |>.mpr; right
      rw [List.all_eq_true] at hm ⊢; intro u hu
      rcases Bool.or_eq_true _ _ |>.mp (hm u hu) with hc | hmu
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hc)
      · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hsub u hmu))

end LDomGame
