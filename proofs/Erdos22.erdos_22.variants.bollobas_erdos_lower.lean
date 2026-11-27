import FormalConjectures.ErdosProblems.«22»

/-!
# Bollobás–Erdős Ramsey–Turán Lower Bound (Erdős Problem 22)

Self-contained proof of the Bollobás–Erdős lower bound via finite lattice-ball graphs,
Hadwiger–Ohmann box Brunn–Minkowski, Householder reflection invariance, and finite blowups.
-/

-- Problem: Erdős Problem 22 — bollobas erdos lower
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/22.lean:91
-- Credit: @EtienneLefranc

noncomputable section

namespace OMA.BollobasErdos

open Filter SimpleGraph MeasureTheory
open scoped Classical Pointwise

/- ### Section 1: Euclidean inner product and squared norm on `Fin d → ℝ` -/

def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (x i) ^ 2

def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i

lemma sqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sqNorm_zero {d : ℕ} : sqNorm (0 : Fin d → ℝ) = 0 := by
  simp [sqNorm]

lemma sqNorm_neg {d : ℕ} (x : Fin d → ℝ) : sqNorm (-x) = sqNorm x := by
  simp [sqNorm]

lemma sqNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : sqNorm (c • x) = c ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

lemma dot_comm {d : ℕ} (x y : Fin d → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_self {d : ℕ} (x : Fin d → ℝ) : dot x x = sqNorm x := by
  simp only [dot, sqNorm, sq]

lemma dot_add_left {d : ℕ} (x y z : Fin d → ℝ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {d : ℕ} (x y z : Fin d → ℝ) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {d : ℕ} (x y z : Fin d → ℝ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {d : ℕ} (x y z : Fin d → ℝ) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_neg_right {d : ℕ} (x y : Fin d → ℝ) : dot x (-y) = -dot x y := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma sqNorm_add {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (x + y) = sqNorm x + 2 * dot x y + sqNorm y := by
  simp only [sqNorm, dot, Pi.add_apply, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqNorm_sub {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (x - y) = sqNorm x - 2 * dot x y + sqNorm y := by
  simp only [sqNorm, dot, Pi.sub_apply, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma sqNorm_sub_comm {d : ℕ} (x y : Fin d → ℝ) : sqNorm (x - y) = sqNorm (y - x) := by
  simp only [sqNorm, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma parallelogram {d : ℕ} (x y : Fin d → ℝ) :
    sqNorm (x + y) + sqNorm (x - y) = 2 * sqNorm x + 2 * sqNorm y := by
  linarith [sqNorm_add x y, sqNorm_sub x y]

lemma triangle_sqNorm_id {d : ℕ} (x y z : Fin d → ℝ) :
    sqNorm (x + y + z) + sqNorm (x - y) + sqNorm (y - z) + sqNorm (z - x) =
      3 * (sqNorm x + sqNorm y + sqNorm z) := by
  simp only [sqNorm, Pi.add_apply, Pi.sub_apply]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma dot_sq_le {d : ℕ} (x y : Fin d → ℝ) : (dot x y) ^ 2 ≤ sqNorm x * sqNorm y :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma abs_dot_le {d : ℕ} (x y : Fin d → ℝ) :
    |dot x y| ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by
  have h1 : |dot x y| ^ 2 ≤ (Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (sqNorm_nonneg x), Real.sq_sqrt (sqNorm_nonneg y)]
    exact dot_sq_le x y
  have h2 : 0 ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) := by positivity
  nlinarith [abs_nonneg (dot x y)]

lemma sqrt_sqNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    Real.sqrt (sqNorm (x + y)) ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by
  have h0 : 0 ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by positivity
  rw [Real.sqrt_le_left h0, sqNorm_add]
  have hcs : dot x y ≤ Real.sqrt (sqNorm x) * Real.sqrt (sqNorm y) :=
    (le_abs_self _).trans (abs_dot_le x y)
  have hx := Real.sq_sqrt (sqNorm_nonneg x)
  have hy := Real.sq_sqrt (sqNorm_nonneg y)
  nlinarith

lemma sqrt_sqNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    Real.sqrt (sqNorm (x - y)) ≤ Real.sqrt (sqNorm x) + Real.sqrt (sqNorm y) := by
  simpa [sub_eq_add_neg, sqNorm_neg] using sqrt_sqNorm_add_le x (-y)

lemma sqNorm_fin_succ {k : ℕ} (x : Fin (k + 1) → ℝ) :
    sqNorm x = (x 0) ^ 2 + sqNorm (fun j : Fin k => x j.succ) := by
  simp [sqNorm, Fin.sum_univ_succ]

/- ### Section 2: Open Boxes and Hadwiger–Ohmann Box Brunn–Minkowski -/

structure Box (d : ℕ) where
  lo : Fin d → ℝ
  hi : Fin d → ℝ
  lt : ∀ i, lo i < hi i

namespace Box

def set {d : ℕ} (B : Box d) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (B.lo i) (B.hi i)

def vol {d : ℕ} (B : Box d) : ℝ :=
  ∏ i : Fin d, (B.hi i - B.lo i)

lemma vol_pos {d : ℕ} (B : Box d) : 0 < B.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (B.lt i)

lemma isOpen_set {d : ℕ} (B : Box d) : IsOpen B.set :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

lemma volume_set {d : ℕ} (B : Box d) : volume B.set = ENNReal.ofReal B.vol := by
  rw [Box.set]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun i => Set.Ioo (B.lo i) (B.hi i)) = ENNReal.ofReal B.vol
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Ioo]
  rw [Box.vol, ENNReal.ofReal_prod_of_nonneg fun i _ => sub_nonneg.mpr (B.lt i).le]

def add {d : ℕ} (A B : Box d) : Box d where
  lo := A.lo + B.lo
  hi := A.hi + B.hi
  lt i := add_lt_add (A.lt i) (B.lt i)

lemma add_comm_set {d : ℕ} (A B : Box d) : (A.add B).set = (B.add A).set := by
  ext x
  simp [Box.set, Box.add, _root_.add_comm]

lemma set_mono {d : ℕ} {A B : Box d} (hlo : ∀ i, B.lo i ≤ A.lo i) (hhi : ∀ i, A.hi i ≤ B.hi i) :
    A.set ⊆ B.set := by
  intro x hx i _
  have hxi := hx i trivial
  exact ⟨lt_of_le_of_lt (hlo i) hxi.1, lt_of_lt_of_le hxi.2 (hhi i)⟩

lemma add_mono_bounds {d : ℕ} {A A' B B' : Box d}
    (hAlo : ∀ i, A'.lo i ≤ A.lo i) (hAhi : ∀ i, A.hi i ≤ A'.hi i)
    (hBlo : ∀ i, B'.lo i ≤ B.lo i) (hBhi : ∀ i, B.hi i ≤ B'.hi i) :
    (A.add B).set ⊆ (A'.add B').set :=
  set_mono (fun i => add_le_add (hAlo i) (hBlo i)) (fun i => add_le_add (hAhi i) (hBhi i))

lemma exists_sep_coord_of_disjoint {d : ℕ} {A B : Box d} (hdisj : Disjoint A.set B.set) :
    ∃ k : Fin d, A.hi k ≤ B.lo k ∨ B.hi k ≤ A.lo k := by
  by_contra h
  push Not at h
  let x : Fin d → ℝ := fun i => (max (A.lo i) (B.lo i) + min (A.hi i) (B.hi i)) / 2
  have hlt : ∀ i, max (A.lo i) (B.lo i) < min (A.hi i) (B.hi i) := fun i =>
    max_lt (lt_min (A.lt i) (h i).2) (lt_min (h i).1 (B.lt i))
  have hxA : x ∈ A.set := fun i _ =>
    ⟨by dsimp only [x]; linarith [le_max_left (A.lo i) (B.lo i), hlt i],
     by dsimp only [x]; linarith [min_le_left (A.hi i) (B.hi i), hlt i]⟩
  have hxB : x ∈ B.set := fun i _ =>
    ⟨by dsimp only [x]; linarith [le_max_right (A.lo i) (B.lo i), hlt i],
     by dsimp only [x]; linarith [min_le_right (A.hi i) (B.hi i), hlt i]⟩
  exact Set.disjoint_left.mp hdisj hxA hxB

def truncHi {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : B.lo k < c) : Box d where
  lo := B.lo
  hi := Function.update B.hi k (min (B.hi k) c)
  lt i := by
    by_cases hi : i = k
    · subst hi; simp [lt_min (B.lt i) hc]
    · simp [hi, B.lt i]

def truncLo {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : c < B.hi k) : Box d where
  lo := Function.update B.lo k (max (B.lo k) c)
  hi := B.hi
  lt i := by
    by_cases hi : i = k
    · subst hi; simp [max_lt (B.lt i) hc]
    · simp [hi, B.lt i]

lemma truncHi_subset {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : B.lo k < c) :
    (B.truncHi k c hc).set ⊆ B.set := by
  refine set_mono (fun _ => le_rfl) fun i => ?_
  by_cases hi : i = k
  · subst hi; simp [truncHi]
  · simp [truncHi, hi]

lemma truncLo_subset {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : c < B.hi k) :
    (B.truncLo k c hc).set ⊆ B.set := by
  refine set_mono (fun i => ?_) (fun _ => le_rfl)
  by_cases hi : i = k
  · subst hi; simp [truncLo]
  · simp [truncLo, hi]

def leftSlice {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) : List (Box d) :=
  L.filterMap fun B => if h : B.lo k < c then some (B.truncHi k c h) else none

def rightSlice {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) : List (Box d) :=
  L.filterMap fun B => if h : c < B.hi k then some (B.truncLo k c h) else none

def listVol {d : ℕ} (L : List (Box d)) : ℝ :=
  (L.map Box.vol).sum

def boxSumSet {d : ℕ} (L₁ L₂ : List (Box d)) : Set (Fin d → ℝ) :=
  ⋃ A ∈ L₁, ⋃ B ∈ L₂, (A.add B).set

lemma isOpen_boxSumSet {d : ℕ} (L₁ L₂ : List (Box d)) : IsOpen (boxSumSet L₁ L₂) :=
  isOpen_biUnion fun A _ => isOpen_biUnion fun B _ => (A.add B).isOpen_set

lemma boxSumSet_comm {d : ℕ} (L₁ L₂ : List (Box d)) : boxSumSet L₁ L₂ = boxSumSet L₂ L₁ := by
  ext x
  simp only [boxSumSet, Set.mem_iUnion]
  constructor
  · rintro ⟨A, hA, B, hB, hx⟩
    exact ⟨B, hB, A, hA, by rwa [add_comm_set]⟩
  · rintro ⟨B, hB, A, hA, hx⟩
    exact ⟨A, hA, B, hB, by rwa [add_comm_set]⟩

lemma listVol_pos_of_ne_nil {d : ℕ} {L : List (Box d)} (hL : L ≠ []) : 0 < listVol L := by
  cases L with
  | nil => contradiction
  | cons B t =>
    simp only [listVol, List.map_cons, List.sum_cons]
    have h1 : 0 < B.vol := B.vol_pos
    have h2 : 0 ≤ (t.map Box.vol).sum :=
      List.sum_nonneg fun r hr => by
        obtain ⟨C, _, rfl⟩ := List.mem_map.mp hr
        exact C.vol_pos.le
    linarith

lemma ne_nil_of_listVol_pos {d : ℕ} {L : List (Box d)} (h : 0 < listVol L) : L ≠ [] := by
  rintro rfl
  simp [listVol] at h

lemma truncHi_vol {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : B.lo k < c) :
    (B.truncHi k c hc).vol =
      (∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i)) * (min (B.hi k) c - B.lo k) := by
  rw [Box.vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp [truncHi, hik]
  · simp [truncHi]

lemma truncLo_vol {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (hc : c < B.hi k) :
    (B.truncLo k c hc).vol =
      (∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i)) * (B.hi k - max (B.lo k) c) := by
  rw [Box.vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    simp [truncLo, hik]
  · simp [truncLo]

def leftBoxVol {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) : ℝ :=
  (∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i)) * max 0 (min (B.hi k) c - B.lo k)

def rightBoxVol {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) : ℝ :=
  (∏ i ∈ Finset.univ.erase k, (B.hi i - B.lo i)) * max 0 (B.hi k - max (B.lo k) c)

lemma leftSlice_cons {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (t : List (Box d)) :
    leftSlice k c (B :: t) =
      if h : B.lo k < c then B.truncHi k c h :: leftSlice k c t else leftSlice k c t := by
  simp only [leftSlice, List.filterMap_cons]
  split_ifs <;> rfl

lemma rightSlice_cons {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) (t : List (Box d)) :
    rightSlice k c (B :: t) =
      if h : c < B.hi k then B.truncLo k c h :: rightSlice k c t else rightSlice k c t := by
  simp only [rightSlice, List.filterMap_cons]
  split_ifs <;> rfl

lemma listVol_leftSlice {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) :
    listVol (leftSlice k c L) = (L.map (leftBoxVol k c)).sum := by
  induction L with
  | nil => simp [listVol, leftSlice]
  | cons B t ih =>
    rw [leftSlice_cons]
    simp only [List.map_cons, List.sum_cons]
    by_cases h : B.lo k < c
    · simp only [dif_pos h, listVol, List.map_cons, List.sum_cons]
      rw [← listVol, ih, truncHi_vol]
      have hpos : 0 ≤ min (B.hi k) c - B.lo k := by
        have := lt_min (B.lt k) h; linarith
      simp [leftBoxVol, max_eq_right hpos]
    · simp only [dif_neg h]
      rw [ih]
      have hle : min (B.hi k) c - B.lo k ≤ 0 := by
        have : c ≤ B.lo k := not_lt.mp h
        linarith [min_le_right (B.hi k) c]
      simp [leftBoxVol, max_eq_left hle]

lemma listVol_rightSlice {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) :
    listVol (rightSlice k c L) = (L.map (rightBoxVol k c)).sum := by
  induction L with
  | nil => simp [listVol, rightSlice]
  | cons B t ih =>
    rw [rightSlice_cons]
    simp only [List.map_cons, List.sum_cons]
    by_cases h : c < B.hi k
    · simp only [dif_pos h, listVol, List.map_cons, List.sum_cons]
      rw [← listVol, ih, truncLo_vol]
      have hpos : 0 ≤ B.hi k - max (B.lo k) c := by
        have := max_lt (B.lt k) h; linarith
      simp [rightBoxVol, max_eq_right hpos]
    · simp only [dif_neg h]
      rw [ih]
      have hle : B.hi k - max (B.lo k) c ≤ 0 := by
        have : B.hi k ≤ c := not_lt.mp h
        linarith [le_max_right (B.lo k) c]
      simp [rightBoxVol, max_eq_left hle]

lemma leftBoxVol_add_rightBoxVol {d : ℕ} (k : Fin d) (c : ℝ) (B : Box d) :
    leftBoxVol k c B + rightBoxVol k c B = B.vol := by
  simp only [leftBoxVol, rightBoxVol, ← mul_add]
  have hsplit : max 0 (min (B.hi k) c - B.lo k) + max 0 (B.hi k - max (B.lo k) c) =
      B.hi k - B.lo k := by
    have hlt := B.lt k
    rcases le_total c (B.lo k) with h1 | h1
    · rw [min_eq_right (h1.trans hlt.le), max_eq_left h1, max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_total c (B.hi k) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [min_eq_left h2, max_eq_right h1, max_eq_right (by linarith),
          max_eq_left (by linarith)]
        ring
  rw [hsplit, Box.vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]

lemma listVol_leftSlice_add_rightSlice {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) :
    listVol (leftSlice k c L) + listVol (rightSlice k c L) = listVol L := by
  rw [listVol_leftSlice, listVol_rightSlice, listVol]
  induction L with
  | nil => simp
  | cons B t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [leftBoxVol_add_rightBoxVol k c B, ih]

lemma continuous_listVol_leftSlice {d : ℕ} (k : Fin d) (L : List (Box d)) :
    Continuous fun c : ℝ => listVol (leftSlice k c L) := by
  have hcont : ∀ M : List (Box d), Continuous fun c : ℝ => (M.map (leftBoxVol k c)).sum := by
    intro M
    induction M with
    | nil => simpa using continuous_const
    | cons B t ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ ih
      unfold leftBoxVol
      fun_prop
  have heq : (fun c : ℝ => listVol (leftSlice k c L)) =
      fun c => (L.map (leftBoxVol k c)).sum := funext fun c => listVol_leftSlice k c L
  rw [heq]
  exact hcont L

lemma exists_cut_for_vol {d : ℕ} (k : Fin d) (L : List (Box d))
    {target : ℝ} (h0 : 0 < target) (h1 : target < listVol L) :
    ∃ t₀ : ℝ, listVol (leftSlice k t₀ L) = target := by
  let a : ℝ := (L.map fun B => B.lo k).foldr min 0
  let b : ℝ := (L.map fun B => B.hi k).foldr max 0
  have ha_gen : ∀ M : List (Box d), ∀ B ∈ M, (M.map fun C => C.lo k).foldr min 0 ≤ B.lo k := by
    intro M
    induction M with
    | nil => intro B hB; cases hB
    | cons C t ih =>
      intro B hB
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hB with rfl | hBt
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih B hBt)
  have hb_gen : ∀ M : List (Box d), ∀ B ∈ M, B.hi k ≤ (M.map fun C => C.hi k).foldr max 0 := by
    intro M
    induction M with
    | nil => intro B hB; cases hB
    | cons C t ih =>
      intro B hB
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hB with rfl | hBt
      · exact le_max_left _ _
      · exact (ih B hBt).trans (le_max_right _ _)
  have ha : ∀ B ∈ L, a ≤ B.lo k := ha_gen L
  have hb : ∀ B ∈ L, B.hi k ≤ b := hb_gen L
  have hL_ne : L ≠ [] := ne_nil_of_listVol_pos (h0.trans h1)
  have hab : a ≤ b := by
    cases L with
    | nil => contradiction
    | cons C t => exact (ha C (List.mem_cons_self ..)).trans ((C.lt k).le.trans (hb C (List.mem_cons_self ..)))
  have hfa : listVol (leftSlice k a L) = 0 := by
    rw [listVol_leftSlice]
    refine List.sum_eq_zero fun r hr => ?_
    obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hr
    have hle : min (B.hi k) a - B.lo k ≤ 0 := by linarith [min_le_right (B.hi k) a, ha B hBL]
    simp [leftBoxVol, max_eq_left hle]
  have hfb : listVol (leftSlice k b L) = listVol L := by
    rw [listVol_leftSlice, listVol]
    congr 1
    refine List.map_congr_left fun B hBL => ?_
    have hB := hb B hBL
    rw [leftBoxVol, min_eq_left hB, max_eq_right (sub_nonneg.mpr (B.lt k).le),
      Box.vol, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  have hmem : target ∈ Set.Icc (listVol (leftSlice k a L)) (listVol (leftSlice k b L)) := by
    rw [hfa, hfb]
    exact ⟨h0.le, h1.le⟩
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc hab (continuous_listVol_leftSlice k L).continuousOn hmem
  exact ⟨t₀, ht₀⟩

lemma pairwise_disjoint_leftSlice {d : ℕ} (k : Fin d) (c : ℝ) {L : List (Box d)}
    (hp : L.Pairwise fun A B => Disjoint A.set B.set) :
    (leftSlice k c L).Pairwise fun A B => Disjoint A.set B.set := by
  induction L with
  | nil => simp [leftSlice]
  | cons B t ih =>
    rw [List.pairwise_cons] at hp
    rw [leftSlice_cons]
    by_cases h : B.lo k < c
    · simp only [dif_pos h, List.pairwise_cons]
      refine ⟨fun C hC => ?_, ih hp.2⟩
      obtain ⟨D, hDt, hDC⟩ := List.mem_filterMap.mp hC
      by_cases hD : D.lo k < c
      · simp only [dif_pos hD, Option.some.injEq] at hDC
        subst hDC
        exact (hp.1 D hDt).mono (truncHi_subset k c B h) (truncHi_subset k c D hD)
      · simp [dif_neg hD] at hDC
    · simp only [dif_neg h]
      exact ih hp.2

lemma pairwise_disjoint_rightSlice {d : ℕ} (k : Fin d) (c : ℝ) {L : List (Box d)}
    (hp : L.Pairwise fun A B => Disjoint A.set B.set) :
    (rightSlice k c L).Pairwise fun A B => Disjoint A.set B.set := by
  induction L with
  | nil => simp [rightSlice]
  | cons B t ih =>
    rw [List.pairwise_cons] at hp
    rw [rightSlice_cons]
    by_cases h : c < B.hi k
    · simp only [dif_pos h, List.pairwise_cons]
      refine ⟨fun C hC => ?_, ih hp.2⟩
      obtain ⟨D, hDt, hDC⟩ := List.mem_filterMap.mp hC
      by_cases hD : c < D.hi k
      · simp only [dif_pos hD, Option.some.injEq] at hDC
        subst hDC
        exact (hp.1 D hDt).mono (truncLo_subset k c B h) (truncLo_subset k c D hD)
      · simp [dif_neg hD] at hDC
    · simp only [dif_neg h]
      exact ih hp.2

lemma length_leftSlice_le {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) :
    (leftSlice k c L).length ≤ L.length := by
  induction L with
  | nil => simp [leftSlice]
  | cons B t ih =>
    rw [leftSlice_cons]
    split_ifs <;> simp <;> omega

lemma length_rightSlice_le {d : ℕ} (k : Fin d) (c : ℝ) (L : List (Box d)) :
    (rightSlice k c L).length ≤ L.length := by
  induction L with
  | nil => simp [rightSlice]
  | cons B t ih =>
    rw [rightSlice_cons]
    split_ifs <;> simp <;> omega

lemma length_leftSlice_lt {d : ℕ} (k : Fin d) (c : ℝ) {L : List (Box d)}
    {B : Box d} (hB : B ∈ L) (hdrop : c ≤ B.lo k) :
    (leftSlice k c L).length < L.length := by
  induction L with
  | nil => cases hB
  | cons A t ih =>
    rw [leftSlice_cons, List.length_cons]
    rcases List.mem_cons.mp hB with rfl | hBt
    · have hnot : ¬ B.lo k < c := not_lt.mpr hdrop
      simp only [dif_neg hnot]
      exact Nat.lt_succ_of_le (length_leftSlice_le k c t)
    · have hlt := ih hBt
      split_ifs <;> simp <;> omega

lemma length_rightSlice_lt {d : ℕ} (k : Fin d) (c : ℝ) {L : List (Box d)}
    {B : Box d} (hB : B ∈ L) (hdrop : B.hi k ≤ c) :
    (rightSlice k c L).length < L.length := by
  induction L with
  | nil => cases hB
  | cons A t ih =>
    rw [rightSlice_cons, List.length_cons]
    rcases List.mem_cons.mp hB with rfl | hBt
    · have hnot : ¬ c < B.hi k := not_lt.mpr hdrop
      simp only [dif_neg hnot]
      exact Nat.lt_succ_of_le (length_rightSlice_le k c t)
    · have hlt := ih hBt
      split_ifs <;> simp <;> omega

lemma boxSumSet_leftSlice_subset {d : ℕ} (k : Fin d) (c t₀ : ℝ) (L₁ L₂ : List (Box d)) :
    boxSumSet (leftSlice k c L₁) (leftSlice k t₀ L₂) ⊆ boxSumSet L₁ L₂ := by
  intro x hx
  simp only [boxSumSet, Set.mem_iUnion] at hx ⊢
  obtain ⟨A', hA', B', hB', hxAB⟩ := hx
  obtain ⟨A, hAL, hAA'⟩ := List.mem_filterMap.mp hA'
  obtain ⟨B, hBL, hBB'⟩ := List.mem_filterMap.mp hB'
  by_cases hA : A.lo k < c
  · simp only [dif_pos hA, Option.some.injEq] at hAA'
    subst hAA'
    by_cases hB : B.lo k < t₀
    · simp only [dif_pos hB, Option.some.injEq] at hBB'
      subst hBB'
      refine ⟨A, hAL, B, hBL,
        add_mono_bounds (A := A.truncHi k c hA) (A' := A) (B := B.truncHi k t₀ hB) (B' := B)
          (fun _ => le_rfl) ?_ (fun _ => le_rfl) ?_ hxAB⟩
      · intro i; by_cases hi : i = k
        · subst hi; simp [truncHi]
        · simp [truncHi, hi]
      · intro i; by_cases hi : i = k
        · subst hi; simp [truncHi]
        · simp [truncHi, hi]
    · simp [dif_neg hB] at hBB'
  · simp [dif_neg hA] at hAA'

lemma boxSumSet_rightSlice_subset {d : ℕ} (k : Fin d) (c t₀ : ℝ) (L₁ L₂ : List (Box d)) :
    boxSumSet (rightSlice k c L₁) (rightSlice k t₀ L₂) ⊆ boxSumSet L₁ L₂ := by
  intro x hx
  simp only [boxSumSet, Set.mem_iUnion] at hx ⊢
  obtain ⟨A', hA', B', hB', hxAB⟩ := hx
  obtain ⟨A, hAL, hAA'⟩ := List.mem_filterMap.mp hA'
  obtain ⟨B, hBL, hBB'⟩ := List.mem_filterMap.mp hB'
  by_cases hA : c < A.hi k
  · simp only [dif_pos hA, Option.some.injEq] at hAA'
    subst hAA'
    by_cases hB : t₀ < B.hi k
    · simp only [dif_pos hB, Option.some.injEq] at hBB'
      subst hBB'
      refine ⟨A, hAL, B, hBL,
        add_mono_bounds (A := A.truncLo k c hA) (A' := A) (B := B.truncLo k t₀ hB) (B' := B)
          ?_ (fun _ => le_rfl) ?_ (fun _ => le_rfl) hxAB⟩
      · intro i; by_cases hi : i = k
        · subst hi; simp [truncLo]
        · simp [truncLo, hi]
      · intro i; by_cases hi : i = k
        · subst hi; simp [truncLo]
        · simp [truncLo, hi]
    · simp [dif_neg hB] at hBB'
  · simp [dif_neg hA] at hAA'

lemma disjoint_boxSumSet_slices {d : ℕ} (k : Fin d) (c t₀ : ℝ) (L₁ L₂ : List (Box d)) :
    Disjoint (boxSumSet (leftSlice k c L₁) (leftSlice k t₀ L₂))
             (boxSumSet (rightSlice k c L₁) (rightSlice k t₀ L₂)) := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  simp only [boxSumSet, Set.mem_iUnion] at hxL hxR
  obtain ⟨A₁, hA₁, B₁, hB₁, hx₁⟩ := hxL
  obtain ⟨A₂, hA₂, B₂, hB₂, hx₂⟩ := hxR
  have hlt : x k < c + t₀ := by
    have hk := (hx₁ k trivial).2
    obtain ⟨A, _, hAA⟩ := List.mem_filterMap.mp hA₁
    obtain ⟨B, _, hBB⟩ := List.mem_filterMap.mp hB₁
    have hAk : A₁.hi k ≤ c := by
      split_ifs at hAA with h; simp only [Option.some.injEq] at hAA; subst hAA
      simp [truncHi]
    have hBk : B₁.hi k ≤ t₀ := by
      split_ifs at hBB with h; simp only [Option.some.injEq] at hBB; subst hBB
      simp [truncHi]
    simp only [Box.add, Pi.add_apply] at hk
    linarith
  have hgt : c + t₀ < x k := by
    have hk := (hx₂ k trivial).1
    obtain ⟨A, _, hAA⟩ := List.mem_filterMap.mp hA₂
    obtain ⟨B, _, hBB⟩ := List.mem_filterMap.mp hB₂
    have hAk : c ≤ A₂.lo k := by
      split_ifs at hAA with h; simp only [Option.some.injEq] at hAA; subst hAA
      simp [truncLo]
    have hBk : t₀ ≤ B₂.lo k := by
      split_ifs at hBB with h; simp only [Option.some.injEq] at hBB; subst hBB
      simp [truncLo]
    simp only [Box.add, Pi.add_apply] at hk
    linarith
  linarith

lemma rpow_inv_pow_eq {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((d : ℝ)⁻¹)) ^ d = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hd0, Real.rpow_one]

lemma single_box_brunn_minkowski {d : ℕ} (hd : 0 < d) (A B : Box d) :
    (A.vol ^ ((d : ℝ)⁻¹) + B.vol ^ ((d : ℝ)⁻¹)) ^ d ≤ (A.add B).vol := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let u : Fin d → ℝ := fun i => A.hi i - A.lo i
  let v : Fin d → ℝ := fun i => B.hi i - B.lo i
  have hu : ∀ i, 0 < u i := fun i => sub_pos.mpr (A.lt i)
  have hv : ∀ i, 0 < v i := fun i => sub_pos.mpr (B.lt i)
  have hAB : (A.add B).vol = ∏ i : Fin d, (u i + v i) := by
    simp only [Box.vol, Box.add, Pi.add_apply, u, v]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hvolAB : 0 < (A.add B).vol := (A.add B).vol_pos
  have ham1 : (∏ i : Fin d, (u i / (u i + v i))) ^ ((d : ℝ)⁻¹) ≤
      (∑ i : Fin d, u i / (u i + v i)) / d := by
    have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun i => u i / (u i + v i)) (fun _ _ => zero_le_one) (by simpa using hdpos)
      (fun i _ => div_nonneg (hu i).le (add_pos (hu i) (hv i)).le)
    simpa [Real.rpow_one, one_mul] using h
  have ham2 : (∏ i : Fin d, (v i / (u i + v i))) ^ ((d : ℝ)⁻¹) ≤
      (∑ i : Fin d, v i / (u i + v i)) / d := by
    have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin d => (1 : ℝ))
      (fun i => v i / (u i + v i)) (fun _ _ => zero_le_one) (by simpa using hdpos)
      (fun i _ => div_nonneg (hv i).le (add_pos (hu i) (hv i)).le)
    simpa [Real.rpow_one, one_mul] using h
  have hsum : (∑ i : Fin d, u i / (u i + v i)) / d +
      (∑ i : Fin d, v i / (u i + v i)) / d = 1 := by
    rw [← add_div, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin d, u i / (u i + v i) + v i / (u i + v i) = 1 := fun i => by
      rw [← add_div, div_self (add_pos (hu i) (hv i)).ne']
    simp [hterm, div_self hd0]
  have hprod1 : ∏ i : Fin d, (u i / (u i + v i)) = A.vol / (A.add B).vol := by
    rw [Finset.prod_div_distrib, hAB]; rfl
  have hprod2 : ∏ i : Fin d, (v i / (u i + v i)) = B.vol / (A.add B).vol := by
    rw [Finset.prod_div_distrib, hAB]; rfl
  have hdiv : (A.vol / (A.add B).vol) ^ ((d : ℝ)⁻¹) + (B.vol / (A.add B).vol) ^ ((d : ℝ)⁻¹) ≤ 1 := by
    rw [← hprod1, ← hprod2]; linarith
  have hmul : A.vol ^ ((d : ℝ)⁻¹) + B.vol ^ ((d : ℝ)⁻¹) ≤ (A.add B).vol ^ ((d : ℝ)⁻¹) := by
    have hr1 := Real.div_rpow A.vol_pos.le hvolAB.le ((d : ℝ)⁻¹)
    have hr2 := Real.div_rpow B.vol_pos.le hvolAB.le ((d : ℝ)⁻¹)
    rw [hr1, hr2, ← add_div] at hdiv
    exact (div_le_one (Real.rpow_pos_of_pos hvolAB _)).mp hdiv
  calc (A.vol ^ ((d : ℝ)⁻¹) + B.vol ^ ((d : ℝ)⁻¹)) ^ d
      ≤ ((A.add B).vol ^ ((d : ℝ)⁻¹)) ^ d :=
        pow_le_pow_left₀
          (add_nonneg (Real.rpow_nonneg A.vol_pos.le _) (Real.rpow_nonneg B.vol_pos.le _)) hmul d
    _ = (A.add B).vol := rpow_inv_pow_eq hd hvolAB.le

lemma hadwiger_ohmann_step {d : ℕ} (hd : 0 < d) {n : ℕ}
    (ih : ∀ m < n, ∀ M₁ M₂ : List (Box d),
      M₁.length + M₂.length ≤ m →
      M₁ ≠ [] → M₂ ≠ [] →
      (M₁.Pairwise fun A B => Disjoint A.set B.set) →
      (M₂.Pairwise fun A B => Disjoint A.set B.set) →
      ENNReal.ofReal ((listVol M₁ ^ ((d : ℝ)⁻¹) + listVol M₂ ^ ((d : ℝ)⁻¹)) ^ d) ≤
        volume (boxSumSet M₁ M₂))
    {A₁ A₂ : Box d} {rest L₂ : List (Box d)}
    (hlen : (A₁ :: A₂ :: rest).length + L₂.length ≤ n)
    (hne₂ : L₂ ≠ [])
    (hp₁ : (A₁ :: A₂ :: rest).Pairwise fun A B => Disjoint A.set B.set)
    (hp₂ : L₂.Pairwise fun A B => Disjoint A.set B.set) :
    ENNReal.ofReal
      ((listVol (A₁ :: A₂ :: rest) ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d) ≤
      volume (boxSumSet (A₁ :: A₂ :: rest) L₂) := by
  have hdisj12 : Disjoint A₁.set A₂.set :=
    (List.pairwise_cons.mp hp₁).1 A₂ (List.mem_cons_self ..)
  obtain ⟨k, hsep⟩ := exists_sep_coord_of_disjoint hdisj12
  let L := A₁ :: A₂ :: rest
  have hLlen : L.length = (A₁ :: A₂ :: rest).length := rfl
  have hsep_ex : ∃ c : ℝ,
      (∃ B ∈ L, B.lo k < c) ∧ (∃ B ∈ L, c ≤ B.lo k) ∧
      (∃ B ∈ L, c < B.hi k) ∧ (∃ B ∈ L, B.hi k ≤ c) := by
    rcases hsep with h12 | h21
    · exact ⟨A₁.hi k, ⟨A₁, List.mem_cons_self .., A₁.lt k⟩,
        ⟨A₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), h12⟩,
        ⟨A₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), lt_of_le_of_lt h12 (A₂.lt k)⟩,
        ⟨A₁, List.mem_cons_self .., le_rfl⟩⟩
    · exact ⟨A₂.hi k, ⟨A₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), A₂.lt k⟩,
        ⟨A₁, List.mem_cons_self .., h21⟩,
        ⟨A₁, List.mem_cons_self .., lt_of_le_of_lt h21 (A₁.lt k)⟩,
        ⟨A₂, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl⟩⟩
  obtain ⟨c, ⟨B₁, hB₁L, hB₁lt⟩, ⟨B₂, hB₂L, hB₂le⟩, ⟨B₃, hB₃L, hB₃gt⟩, ⟨B₄, hB₄L, hB₄le⟩⟩ := hsep_ex
  have hL_ne : L ≠ [] := by simp [L]
  have hV_pos : 0 < listVol L := listVol_pos_of_ne_nil hL_ne
  have hV2_pos : 0 < listVol L₂ := listVol_pos_of_ne_nil hne₂
  have hL_left_ne : leftSlice k c L ≠ [] := by
    intro heq
    have hmem : B₁.truncHi k c hB₁lt ∈ leftSlice k c L :=
      List.mem_filterMap.mpr ⟨B₁, hB₁L, by simp [dif_pos hB₁lt]⟩
    rw [heq] at hmem; cases hmem
  have hL_right_ne : rightSlice k c L ≠ [] := by
    intro heq
    have hmem : B₃.truncLo k c hB₃gt ∈ rightSlice k c L :=
      List.mem_filterMap.mpr ⟨B₃, hB₃L, by simp [dif_pos hB₃gt]⟩
    rw [heq] at hmem; cases hmem
  have hVL_pos : 0 < listVol (leftSlice k c L) := listVol_pos_of_ne_nil hL_left_ne
  have hVR_pos : 0 < listVol (rightSlice k c L) := listVol_pos_of_ne_nil hL_right_ne
  have hsumL := listVol_leftSlice_add_rightSlice k c L
  let lam : ℝ := listVol (leftSlice k c L) / listVol L
  have hlam0 : 0 < lam := div_pos hVL_pos hV_pos
  have hlam1 : lam < 1 := (div_lt_one hV_pos).mpr (by linarith only [hsumL, hVR_pos])
  obtain ⟨t₀, ht₀⟩ := exists_cut_for_vol k L₂
    (mul_pos hlam0 hV2_pos) (mul_lt_of_lt_one_left hV2_pos hlam1)
  have hsum2 := listVol_leftSlice_add_rightSlice k t₀ L₂
  have h2L_pos : 0 < listVol (leftSlice k t₀ L₂) := by rw [ht₀]; positivity
  have h2R_pos : 0 < listVol (rightSlice k t₀ L₂) := by
    linarith only [hsum2, ht₀, mul_lt_of_lt_one_left hV2_pos hlam1]
  have hlen_L : (leftSlice k c L).length + (leftSlice k t₀ L₂).length < n := by
    have hlt1 := length_leftSlice_lt k c hB₂L hB₂le
    have hle2 := length_leftSlice_le k t₀ L₂
    omega
  have hlen_R : (rightSlice k c L).length + (rightSlice k t₀ L₂).length < n := by
    have hlt1 := length_rightSlice_lt k c hB₄L hB₄le
    have hle2 := length_rightSlice_le k t₀ L₂
    omega
  have ihL := ih _ hlen_L (leftSlice k c L) (leftSlice k t₀ L₂) le_rfl
    hL_left_ne (ne_nil_of_listVol_pos h2L_pos)
    (pairwise_disjoint_leftSlice k c hp₁) (pairwise_disjoint_leftSlice k t₀ hp₂)
  have ihR := ih _ hlen_R (rightSlice k c L) (rightSlice k t₀ L₂) le_rfl
    hL_right_ne (ne_nil_of_listVol_pos h2R_pos)
    (pairwise_disjoint_rightSlice k c hp₁) (pairwise_disjoint_rightSlice k t₀ hp₂)
  have hscaleL : (listVol (leftSlice k c L) ^ ((d : ℝ)⁻¹) +
      listVol (leftSlice k t₀ L₂) ^ ((d : ℝ)⁻¹)) ^ d =
      lam * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d := by
    have h1e : listVol (leftSlice k c L) = lam * listVol L := (div_mul_cancel₀ _ hV_pos.ne').symm
    rw [h1e, ht₀, Real.mul_rpow hlam0.le hV_pos.le, Real.mul_rpow hlam0.le hV2_pos.le,
      ← mul_add, mul_pow, rpow_inv_pow_eq hd hlam0.le]
  have hscaleR : (listVol (rightSlice k c L) ^ ((d : ℝ)⁻¹) +
      listVol (rightSlice k t₀ L₂) ^ ((d : ℝ)⁻¹)) ^ d =
      (1 - lam) * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d := by
    have h1e : listVol (rightSlice k c L) = (1 - lam) * listVol L := by
      have hmul : lam * listVol L = listVol (leftSlice k c L) := div_mul_cancel₀ _ hV_pos.ne'
      linarith only [hsumL, hmul]
    have h2e : listVol (rightSlice k t₀ L₂) = (1 - lam) * listVol L₂ := by
      linarith only [hsum2, ht₀]
    rw [h1e, h2e, Real.mul_rpow (by linarith only [hlam1]) hV_pos.le,
      Real.mul_rpow (by linarith only [hlam1]) hV2_pos.le, ← mul_add, mul_pow,
      rpow_inv_pow_eq hd (by linarith only [hlam1])]
  rw [hscaleL] at ihL
  rw [hscaleR] at ihR
  have hM : 0 ≤ (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d :=
    pow_nonneg (add_nonneg (Real.rpow_nonneg hV_pos.le _) (Real.rpow_nonneg hV2_pos.le _)) d
  calc ENNReal.ofReal ((listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d)
      = ENNReal.ofReal (lam * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d +
          (1 - lam) * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d) := by
        congr 1; ring
    _ = ENNReal.ofReal (lam * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d) +
        ENNReal.ofReal ((1 - lam) * (listVol L ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d) :=
        ENNReal.ofReal_add (mul_nonneg hlam0.le hM) (mul_nonneg (by linarith only [hlam1]) hM)
    _ ≤ volume (boxSumSet (leftSlice k c L) (leftSlice k t₀ L₂)) +
        volume (boxSumSet (rightSlice k c L) (rightSlice k t₀ L₂)) := add_le_add ihL ihR
    _ = volume (boxSumSet (leftSlice k c L) (leftSlice k t₀ L₂) ∪
          boxSumSet (rightSlice k c L) (rightSlice k t₀ L₂)) :=
        (measure_union (disjoint_boxSumSet_slices k c t₀ L L₂)
          (isOpen_boxSumSet _ _).measurableSet).symm
    _ ≤ volume (boxSumSet L L₂) :=
        measure_mono (Set.union_subset (boxSumSet_leftSlice_subset k c t₀ L L₂)
          (boxSumSet_rightSlice_subset k c t₀ L L₂))

theorem hadwiger_ohmann {d : ℕ} (hd : 0 < d) :
    ∀ n : ℕ, ∀ L₁ L₂ : List (Box d),
      L₁.length + L₂.length ≤ n →
      L₁ ≠ [] → L₂ ≠ [] →
      (L₁.Pairwise fun A B => Disjoint A.set B.set) →
      (L₂.Pairwise fun A B => Disjoint A.set B.set) →
      ENNReal.ofReal ((listVol L₁ ^ ((d : ℝ)⁻¹) + listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d) ≤
        volume (boxSumSet L₁ L₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L₁ L₂ hlen hne₁ hne₂ hp₁ hp₂
    rcases L₁ with _ | ⟨A₁, _ | ⟨A₂, rest₁⟩⟩
    · contradiction
    · rcases L₂ with _ | ⟨B₁, _ | ⟨B₂, rest₂⟩⟩
      · contradiction
      · have hset : boxSumSet [A₁] [B₁] = (A₁.add B₁).set := by
          ext x; simp [boxSumSet]
        rw [hset, volume_set]
        simp only [listVol, List.map_singleton, List.sum_singleton]
        exact ENNReal.ofReal_le_ofReal (single_box_brunn_minkowski hd A₁ B₁)
      · rw [add_comm, boxSumSet_comm]
        exact hadwiger_ohmann_step hd ih (by omega) hne₁ hp₂ hp₁
    · exact hadwiger_ohmann_step hd ih hlen hne₂ hp₁ hp₂

end Box

/- ### Section 3: Euclidean Balls, Scaling, Cylinder Ratio, and Householder Reflection -/

def ballSet (d : ℕ) (r : ℝ) : Set (Fin d → ℝ) := {x | sqNorm x ≤ r ^ 2}

lemma ballSet_eq_smul {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ballSet d r = r • ballSet d 1 := by
  ext x
  simp only [ballSet, Set.mem_ofPred, Set.mem_smul_set]
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [sqNorm_smul, inv_pow, one_pow]
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using hx)
  · rintro ⟨y, hy, rfl⟩
    rw [sqNorm_smul]
    nlinarith [sq_nonneg r]

lemma volume_ballSet {d : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (ballSet d r) = ENNReal.ofReal (r ^ d) * volume (ballSet d 1) := by
  rw [ballSet_eq_smul hr, Measure.addHaar_smul_of_nonneg volume hr.le,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma volume_ballSet_pos {d : ℕ} (hd : 0 < d) : 0 < volume (ballSet d 1) := by
  let s : ℝ := 1 / (d : ℝ)
  have hs : 0 < s := by positivity
  let B : Box d := ⟨fun _ => -s, fun _ => s, fun _ => by linarith⟩
  have hsub : B.set ⊆ ballSet d 1 := by
    intro x hx
    simp only [ballSet, Set.mem_ofPred, one_pow, sqNorm]
    have hcoord : ∀ i : Fin d, (x i) ^ 2 ≤ s ^ 2 := fun i => by
      have hi := hx i trivial
      simp only [B, Set.mem_Ioo] at hi
      nlinarith
    calc ∑ i : Fin d, (x i) ^ 2
        ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (d : ℝ) * s ^ 2 := by simp
      _ = 1 / (d : ℝ) := by simp only [s]; field_simp
      _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd) (by positivity)
  have hvol : 0 < volume B.set := by
    rw [Box.volume_set]
    exact ENNReal.ofReal_pos.mpr B.vol_pos
  exact lt_of_lt_of_le hvol (measure_mono hsub)

lemma volume_ballSet_ne_top (d : ℕ) : volume (ballSet d 1) ≠ ⊤ := by
  have hsub : ballSet d 1 ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1 := by
    intro x hx i _
    have hle : (x i) ^ 2 ≤ 1 := by
      calc (x i) ^ 2 ≤ sqNorm x :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        _ ≤ 1 ^ 2 := hx
        _ = 1 := one_pow 2
    exact ⟨by nlinarith, by nlinarith⟩
  have hlt : volume (Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1) < ⊤ := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1) < ⊤
    rw [Measure.pi_pi]
    simp_rw [Real.volume_Icc]
    exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
  exact (lt_of_le_of_lt (measure_mono hsub) hlt).ne

lemma volume_piFinSuccAbove_prod {k : ℕ} (A : Set ℝ) (B : Set (Fin k → ℝ)) :
    volume {y : Fin (k + 1) → ℝ | y 0 ∈ A ∧ (fun j : Fin k => y j.succ) ∈ B} =
      volume A * volume B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
  have hpre : {y : Fin (k + 1) → ℝ | y 0 ∈ A ∧ (fun j : Fin k => y j.succ) ∈ B} =
      e ⁻¹' (A ×ˢ B) := by
    ext y
    change (y 0 ∈ A ∧ (fun j : Fin k => y j.succ) ∈ B) ↔ (y 0 ∈ A ∧ Fin.tail y ∈ B)
    rfl
  rw [hpre, ← e.map_apply, hmp.map_eq, Measure.prod_prod]

lemma volume_ballSet_succ_ge {k : ℕ} (hk : 1 ≤ k) :
    volume (ballSet k 1) ≤
      ENNReal.ofReal (Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet (k + 1) 1) := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  let s : ℝ := 1 / Real.sqrt (2 * (k + 1 : ℝ))
  let r : ℝ := 1 - 1 / (2 * (k + 1 : ℝ))
  have hs : 0 < s := by positivity
  have hr : 0 < r := by
    have : (2 : ℝ) ≤ 2 * (k + 1 : ℝ) := by linarith
    have : 1 / (2 * (k + 1 : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hsub : {y : Fin (k + 1) → ℝ | y 0 ∈ Set.Icc (-s) s ∧
      (fun j : Fin k => y j.succ) ∈ ballSet k r} ⊆ ballSet (k + 1) 1 := by
    intro y ⟨hy0, hyrest⟩
    simp only [ballSet, Set.mem_ofPred, one_pow] at hyrest ⊢
    rw [sqNorm_fin_succ]
    have h0sq : (y 0) ^ 2 ≤ s ^ 2 := by
      simp only [Set.mem_Icc] at hy0
      nlinarith
    have hs2 : s ^ 2 = 1 / (2 * (k + 1 : ℝ)) := by
      simp only [s, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (k + 1 : ℝ))]
    have hr2 : r ^ 2 + 1 / (2 * (k + 1 : ℝ)) ≤ 1 := by
      have hge : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
      have hinv : 0 < 1 / (2 * (k + 1 : ℝ)) := by positivity
      have hinv_le : 1 / (2 * (k + 1 : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      simp only [r]
      nlinarith only [hinv, hinv_le]
    linarith
  have hvol : volume {y : Fin (k + 1) → ℝ | y 0 ∈ Set.Icc (-s) s ∧
      (fun j : Fin k => y j.succ) ∈ ballSet k r} ≤ volume (ballSet (k + 1) 1) :=
    measure_mono hsub
  rw [volume_piFinSuccAbove_prod, Real.volume_Icc, volume_ballSet hr] at hvol
  have hbern : (1 / 2 : ℝ) ≤ r ^ k := by
    have h1 : (-2 : ℝ) ≤ -(1 / (2 * (k + 1 : ℝ))) := by
      have : 1 / (2 * (k + 1 : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have h2 := one_add_mul_le_pow h1 k
    have h3 : (k : ℝ) * (1 / (2 * (k + 1 : ℝ))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have heq : 1 + -(1 / (2 * (k + 1 : ℝ))) = r := by ring
    rw [heq] at h2
    linarith
  have hprod_ge : ENNReal.ofReal (1 / Real.sqrt (2 * (k + 1 : ℝ))) ≤
      ENNReal.ofReal (s - -s) * ENNReal.ofReal (r ^ k) := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : s - -s = 2 * s := by ring
    rw [this]
    have hmul : (2 * s) * (1 / 2 : ℝ) ≤ (2 * s) * r ^ k :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    linarith
  have hstep : ENNReal.ofReal (1 / Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet k 1) ≤
      volume (ballSet (k + 1) 1) := by
    calc ENNReal.ofReal (1 / Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet k 1)
        ≤ (ENNReal.ofReal (s - -s) * ENNReal.ofReal (r ^ k)) * volume (ballSet k 1) :=
          mul_le_mul' hprod_ge le_rfl
      _ = ENNReal.ofReal (s - -s) * (ENNReal.ofReal (r ^ k) * volume (ballSet k 1)) := by
          rw [mul_assoc]
      _ ≤ volume (ballSet (k + 1) 1) := hvol
  have hsqrt_pos : 0 < Real.sqrt (2 * (k + 1 : ℝ)) := by positivity
  calc volume (ballSet k 1)
      = (ENNReal.ofReal (Real.sqrt (2 * (k + 1 : ℝ))) *
          ENNReal.ofReal (1 / Real.sqrt (2 * (k + 1 : ℝ)))) * volume (ballSet k 1) := by
        rw [← ENNReal.ofReal_mul hsqrt_pos.le, mul_one_div_cancel hsqrt_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (Real.sqrt (2 * (k + 1 : ℝ))) *
          (ENNReal.ofReal (1 / Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet k 1)) := by
        rw [mul_assoc]
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet (k + 1) 1) :=
        mul_le_mul' le_rfl hstep

def householderMap {d : ℕ} (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (2 * dot w x / sqNorm w) • w
  map_add' x y := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_add_right]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dot_smul_right]
    ring

lemma householder_invol {d : ℕ} {w : Fin d → ℝ} (hw : sqNorm w ≠ 0) (x : Fin d → ℝ) :
    householderMap w (householderMap w x) = x := by
  have hdot : dot w (householderMap w x) = -dot w x := by
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, dot_sub_right, dot_smul_right,
      dot_self]
    field_simp [hw]
    ring
  have h1 : householderMap w (householderMap w x) =
      householderMap w x - (2 * dot w (householderMap w x) / sqNorm w) • w := rfl
  rw [h1, hdot]
  ext i
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma householder_sqNorm {d : ℕ} {w : Fin d → ℝ} (hw : sqNorm w ≠ 0) (x : Fin d → ℝ) :
    sqNorm (householderMap w x) = sqNorm x := by
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, sqNorm_sub, sqNorm_smul,
    dot_smul_right, dot_comm x w]
  field_simp [hw]
  ring

lemma householder_dot {d : ℕ} {w : Fin d → ℝ} (hw : sqNorm w ≠ 0) (x y : Fin d → ℝ) :
    dot (householderMap w x) (householderMap w y) = dot x y := by
  have h1 := householder_sqNorm hw (x + y)
  have h2 := householder_sqNorm hw x
  have h3 := householder_sqNorm hw y
  rw [map_add, sqNorm_add] at h1
  rw [sqNorm_add] at h1
  linarith

lemma householder_abs_det {d : ℕ} {w : Fin d → ℝ} (hw : sqNorm w ≠ 0) :
    |LinearMap.det (householderMap w)| = 1 := by
  have hcomp : (householderMap w).comp (householderMap w) = LinearMap.id :=
    LinearMap.ext fun x => householder_invol hw x
  have hdet : LinearMap.det (householderMap w) * LinearMap.det (householderMap w) = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hsq : |LinearMap.det (householderMap w)| ^ 2 = 1 := by
    rw [sq_abs, sq, hdet]
  nlinarith only [hsq, abs_nonneg (LinearMap.det (householderMap w))]

lemma volume_slab_le {k : ℕ} (hk : 1 ≤ k) {u : Fin (k + 1) → ℝ} (hu : sqNorm u = 1)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    volume {x : Fin (k + 1) → ℝ | sqNorm x ≤ R ^ 2 ∧ |dot u x| ≤ h} ≤
      ENNReal.ofReal (2 * h * R ^ k * Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet (k + 1) 1) := by
  let e0 : Fin (k + 1) → ℝ := Pi.single 0 1
  have he0_norm : sqNorm e0 = 1 := by
    simp [sqNorm, e0, Pi.single_apply]
  have hdot_e0 : ∀ x : Fin (k + 1) → ℝ, dot e0 x = x 0 := fun x => by
    simp [dot, e0, Pi.single_apply]
  let s : ℝ := if u 0 ≤ 0 then 1 else -1
  have hs_sq : s ^ 2 = 1 := by
    simp only [s]; split_ifs <;> norm_num
  have hs_abs : |s| = 1 := by
    simp only [s]; split_ifs <;> norm_num
  have hs_le : s * u 0 ≤ 0 := by
    simp only [s]; split_ifs with h0 <;> linarith
  let w : Fin (k + 1) → ℝ := u - s • e0
  have hw_norm : sqNorm w = 2 - 2 * s * u 0 := by
    simp only [w, sqNorm_sub, hu, sqNorm_smul, he0_norm, hs_sq, dot_smul_right, dot_comm u e0,
      hdot_e0]
    ring
  have hw_ne : sqNorm w ≠ 0 := by linarith only [hw_norm, hs_le]
  let T := householderMap w
  have hTu : T u = s • e0 := by
    have hdot_wu : dot w u = 1 - s * u 0 := by
      simp only [w, dot_sub_left, dot_self, hu, dot_smul_left, hdot_e0]
    have hcoeff : 2 * dot w u / sqNorm w = 1 := by
      rw [div_eq_one_iff_eq hw_ne, hdot_wu, hw_norm]
      ring
    simp only [T, householderMap, LinearMap.coe_mk, AddHom.coe_mk, hcoeff, one_smul, w,
      sub_sub_cancel]
  let A : Set (Fin (k + 1) → ℝ) := {x | sqNorm x ≤ R ^ 2 ∧ |dot u x| ≤ h}
  have hsub : T '' A ⊆ {y : Fin (k + 1) → ℝ | y 0 ∈ Set.Icc (-h) h ∧
      (fun j : Fin k => y j.succ) ∈ ballSet k R} := by
    rintro y ⟨x, ⟨hxR, hxh⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hdot_eq : dot (s • e0) (T x) = dot u x := by
        rw [← hTu, householder_dot hw_ne]
      have h0 : s * (T x 0) = dot u x := by
        simpa [dot_smul_left, hdot_e0] using hdot_eq
      have habs : |T x 0| = |dot u x| := by
        have := congrArg abs h0
        rw [abs_mul, hs_abs, one_mul] at this
        exact this
      simp only [Set.mem_Icc]
      have : |T x 0| ≤ h := habs.symm ▸ hxh
      exact abs_le.mp this
    · simp only [ballSet, Set.mem_ofPred]
      have hsq : sqNorm (T x) = sqNorm x := householder_sqNorm hw_ne x
      rw [sqNorm_fin_succ] at hsq
      nlinarith only [hsq, hxR, sq_nonneg (T x 0)]
  have hvolT : volume (T '' A) = volume A := by
    rw [Measure.addHaar_image_linearMap, householder_abs_det hw_ne, ENNReal.ofReal_one, one_mul]
  calc volume A = volume (T '' A) := hvolT.symm
    _ ≤ volume {y : Fin (k + 1) → ℝ | y 0 ∈ Set.Icc (-h) h ∧
          (fun j : Fin k => y j.succ) ∈ ballSet k R} := measure_mono hsub
    _ = volume (Set.Icc (-h) h) * volume (ballSet k R) := volume_piFinSuccAbove_prod _ _
    _ = ENNReal.ofReal (2 * h) * (ENNReal.ofReal (R ^ k) * volume (ballSet k 1)) := by
        rw [Real.volume_Icc, volume_ballSet hR]; congr 2; ring
    _ ≤ ENNReal.ofReal (2 * h) * (ENNReal.ofReal (R ^ k) *
          (ENNReal.ofReal (Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet (k + 1) 1))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (volume_ballSet_succ_ge hk))
    _ = ENNReal.ofReal (2 * h * R ^ k * Real.sqrt (2 * (k + 1 : ℝ))) *
          volume (ballSet (k + 1) 1) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/- ### Section 4: Lattice Ball, Cubes, and Volume Comparison Lemmas -/

def latticeBall (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun v => ∑ i : Fin d, (v i) ^ 2 ≤ (N : ℤ) ^ 2

def gridPt {d : ℕ} (N : ℕ) (v : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (v i : ℝ) / (N : ℝ)

lemma mem_latticeBall_iff {d N : ℕ} (v : Fin d → ℤ) :
    v ∈ latticeBall d N ↔ ∑ i : Fin d, (v i) ^ 2 ≤ (N : ℤ) ^ 2 := by
  simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro hsum i
  have hsq : (v i) ^ 2 ≤ (N : ℤ) ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)).trans hsum
  constructor <;> nlinarith

lemma zero_mem_latticeBall (d N : ℕ) : (0 : Fin d → ℤ) ∈ latticeBall d N := by
  rw [mem_latticeBall_iff]
  simp

lemma neg_mem_latticeBall {d N : ℕ} {v : Fin d → ℤ} (hv : v ∈ latticeBall d N) :
    -v ∈ latticeBall d N := by
  rw [mem_latticeBall_iff] at hv ⊢
  simpa using hv

lemma sqNorm_gridPt_le_one {d N : ℕ} (hN : 0 < N) {v : Fin d → ℤ} (hv : v ∈ latticeBall d N) :
    sqNorm (gridPt N v) ≤ 1 := by
  rw [mem_latticeBall_iff] at hv
  have hR : ∑ i : Fin d, ((v i : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by exact_mod_cast hv
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [sqNorm, gridPt, div_pow, ← Finset.sum_div]
  exact (div_le_one (sq_pos_of_pos hNpos)).mpr hR

lemma gridPt_neg {d N : ℕ} (v : Fin d → ℤ) : gridPt N (-v) = -gridPt N v := by
  ext i
  simp [gridPt, neg_div]

def gridCube {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) : Box d where
  lo i := (v i : ℝ) / (N : ℝ)
  hi i := ((v i : ℝ) + 1) / (N : ℝ)
  lt i := div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hN)

def negGridCube {d : ℕ} (N : ℕ) (hN : 0 < N) (v : Fin d → ℤ) : Box d where
  lo i := -(((v i : ℝ) + 1) / (N : ℝ))
  hi i := -((v i : ℝ) / (N : ℝ))
  lt i := neg_lt_neg (div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hN))

lemma gridCube_vol {d N : ℕ} (hN : 0 < N) (v : Fin d → ℤ) :
    (gridCube N hN v).vol = (1 / (N : ℝ)) ^ d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [Box.vol, gridCube]
  have hterm : ∀ i : Fin d, ((v i : ℝ) + 1) / (N : ℝ) - (v i : ℝ) / (N : ℝ) = 1 / (N : ℝ) :=
    fun i => by rw [← sub_div]; ring
  simp [hterm]

lemma negGridCube_vol {d N : ℕ} (hN : 0 < N) (v : Fin d → ℤ) :
    (negGridCube N hN v).vol = (1 / (N : ℝ)) ^ d := by
  simp only [Box.vol, negGridCube]
  have hterm : ∀ i : Fin d, -((v i : ℝ) / (N : ℝ)) - -(((v i : ℝ) + 1) / (N : ℝ)) = 1 / (N : ℝ) :=
    fun i => by ring
  simp [hterm]

lemma disjoint_gridCube {d N : ℕ} (hN : 0 < N) {u v : Fin d → ℤ} (huv : u ≠ v) :
    Disjoint (gridCube N hN u).set (gridCube N hN v).set := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : ∃ i : Fin d, u i ≠ v i := by
    by_contra h; push Not at h; exact huv (funext h)
  obtain ⟨i, hi⟩ := hne
  rw [Set.disjoint_left]
  intro x hxu hxv
  have h1 := hxu i trivial
  have h2 := hxv i trivial
  simp only [gridCube, Set.mem_Ioo] at h1 h2
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have : (u i : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have : ((u i : ℝ) + 1) / (N : ℝ) ≤ (v i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right this hNpos.le
    linarith
  · have : (v i : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have : ((v i : ℝ) + 1) / (N : ℝ) ≤ (u i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right this hNpos.le
    linarith

lemma disjoint_negGridCube {d N : ℕ} (hN : 0 < N) {u v : Fin d → ℤ} (huv : u ≠ v) :
    Disjoint (negGridCube N hN u).set (negGridCube N hN v).set := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hne : ∃ i : Fin d, u i ≠ v i := by
    by_contra h; push Not at h; exact huv (funext h)
  obtain ⟨i, hi⟩ := hne
  rw [Set.disjoint_left]
  intro x hxu hxv
  have h1 := hxu i trivial
  have h2 := hxv i trivial
  simp only [negGridCube, Set.mem_Ioo] at h1 h2
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have : (u i : ℝ) + 1 ≤ (v i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have : ((u i : ℝ) + 1) / (N : ℝ) ≤ (v i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right this hNpos.le
    linarith
  · have : (v i : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have : ((v i : ℝ) + 1) / (N : ℝ) ≤ (u i : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right this hNpos.le
    linarith

lemma volume_biUnion_gridCube {d N : ℕ} (hN : 0 < N) (F : Finset (Fin d → ℤ)) :
    volume (⋃ v ∈ F, (gridCube N hN v).set) =
      ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ)) ^ d) := by
  rw [measure_biUnion_finset
    (fun u _ v _ huv => disjoint_gridCube hN huv)
    (fun v _ => (gridCube N hN v).isOpen_set.measurableSet)]
  simp_rw [Box.volume_set, gridCube_vol]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma sqNorm_sub_gridPt_le {d N : ℕ} (hN : 0 < N) {v : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ (gridCube N hN v).set) :
    sqNorm (x - gridPt N v) ≤ (d : ℝ) / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp only [sqNorm, Pi.sub_apply, gridPt]
  have hcoord : ∀ i : Fin d, (x i - (v i : ℝ) / (N : ℝ)) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := fun i => by
    have hi := hx i trivial
    simp only [gridCube, Set.mem_Ioo] at hi
    have h0 : 0 < x i - (v i : ℝ) / (N : ℝ) := by linarith
    have h1 : x i - (v i : ℝ) / (N : ℝ) < 1 / (N : ℝ) := by
      have : ((v i : ℝ) + 1) / (N : ℝ) = (v i : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
      linarith
    nlinarith
  calc ∑ i : Fin d, (x i - (v i : ℝ) / (N : ℝ)) ^ 2
      ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = (d : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
    _ = (d : ℝ) / (N : ℝ) ^ 2 := by ring

lemma latticeBall_volume_lower {d N : ℕ} (hN : 0 < N) (hsub_pos : 0 < 1 - Real.sqrt d / (N : ℝ)) :
    ENNReal.ofReal ((1 - Real.sqrt d / (N : ℝ)) ^ d) * volume (ballSet d 1) ≤
      ENNReal.ofReal (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S := latticeBall d N
  let closedCube (v : Fin d → ℤ) : Set (Fin d → ℝ) :=
    Set.univ.pi fun i => Set.Icc ((v i : ℝ) / (N : ℝ)) (((v i : ℝ) + 1) / (N : ℝ))
  have hcover : ballSet d (1 - Real.sqrt d / (N : ℝ)) ⊆ ⋃ v ∈ S, closedCube v := by
    intro x hx
    let v : Fin d → ℤ := fun i => ⌊(N : ℝ) * x i⌋
    have hv_mem : x ∈ closedCube v := by
      intro i _
      simp only [Set.mem_Icc, v]
      constructor
      · exact (div_le_iff₀ hNpos).mpr (by simpa [mul_comm] using Int.floor_le ((N : ℝ) * x i))
      · exact (le_div_iff₀ hNpos).mpr (by linarith [Int.lt_floor_add_one ((N : ℝ) * x i)])
    have hv_diff : sqNorm (gridPt N v - x) ≤ (d : ℝ) / (N : ℝ) ^ 2 := by
      simp only [sqNorm, Pi.sub_apply, gridPt]
      have hcoord : ∀ i : Fin d, ((v i : ℝ) / (N : ℝ) - x i) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := fun i => by
        have hi := hv_mem i trivial
        simp only [Set.mem_Icc] at hi
        have h1 : ((v i : ℝ) + 1) / (N : ℝ) = (v i : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
        nlinarith
      calc ∑ i : Fin d, ((v i : ℝ) / (N : ℝ) - x i) ^ 2
          ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ = (d : ℝ) / (N : ℝ) ^ 2 := by simp [div_eq_mul_inv, mul_comm]
    have hv_ball : v ∈ S := by
      rw [mem_latticeBall_iff]
      have htri : Real.sqrt (sqNorm (gridPt N v)) ≤
          Real.sqrt (sqNorm x) + Real.sqrt (sqNorm (gridPt N v - x)) := by
        simpa [sub_add_cancel] using sqrt_sqNorm_add_le x (gridPt N v - x)
      have hx_le : Real.sqrt (sqNorm x) ≤ 1 - Real.sqrt d / (N : ℝ) :=
        (Real.sqrt_le_left hsub_pos.le).mpr hx
      have hdiff_le : Real.sqrt (sqNorm (gridPt N v - x)) ≤ Real.sqrt d / (N : ℝ) := by
        calc Real.sqrt (sqNorm (gridPt N v - x))
            ≤ Real.sqrt ((d : ℝ) / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hv_diff
          _ = Real.sqrt d / (N : ℝ) := by
              rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]
      have hsqrt_le : Real.sqrt (sqNorm (gridPt N v)) ≤ 1 := by linarith
      have hsq_le : sqNorm (gridPt N v) ≤ 1 := by
        have := (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp hsqrt_le
        linarith
      simp only [sqNorm, gridPt, div_pow, ← Finset.sum_div] at hsq_le
      have hR : ∑ i : Fin d, ((v i : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 :=
        (div_le_one (sq_pos_of_pos hNpos)).mp hsq_le
      exact_mod_cast hR
    exact Set.mem_biUnion hv_ball hv_mem
  have hvol_closed : ∀ v : Fin d → ℤ, volume (closedCube v) = ENNReal.ofReal ((1 / (N : ℝ)) ^ d) := by
    intro v
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) (closedCube v) = _
    rw [Measure.pi_pi]
    simp_rw [Real.volume_Icc]
    have hterm : ∀ i : Fin d, ((v i : ℝ) + 1) / (N : ℝ) - (v i : ℝ) / (N : ℝ) = 1 / (N : ℝ) :=
      fun i => by rw [← sub_div]; ring
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  calc ENNReal.ofReal ((1 - Real.sqrt d / (N : ℝ)) ^ d) * volume (ballSet d 1)
      = volume (ballSet d (1 - Real.sqrt d / (N : ℝ))) := (volume_ballSet hsub_pos).symm
    _ ≤ volume (⋃ v ∈ S, closedCube v) := measure_mono hcover
    _ ≤ ∑ v ∈ S, volume (closedCube v) := measure_biUnion_finset_le S closedCube
    _ = ENNReal.ofReal ((S.card : ℝ) * (1 / (N : ℝ)) ^ d) := by
        simp_rw [hvol_closed, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

lemma card_le_of_volume_le_ball {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {c_low c_up : ℝ} (hc_low : 0 < c_low) (hc_up : 0 ≤ c_up)
    (hS : ENNReal.ofReal c_low * volume (ballSet d 1) ≤
      ENNReal.ofReal (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d))
    {F : Finset (Fin d → ℤ)}
    (hF : ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ)) ^ d) ≤
      ENNReal.ofReal c_up * volume (ballSet d 1)) :
    (F.card : ℝ) ≤ (c_up / c_low) * ((latticeBall d N).card : ℝ) := by
  have hVpos : volume (ballSet d 1) ≠ 0 := (volume_ballSet_pos hd).ne'
  have hVtop : volume (ballSet d 1) ≠ ⊤ := volume_ballSet_ne_top d
  have hNpow : 0 < (1 / (N : ℝ)) ^ d := by positivity
  have h1 : ENNReal.ofReal (c_low * ((F.card : ℝ) * (1 / (N : ℝ)) ^ d)) * volume (ballSet d 1) ≤
      ENNReal.ofReal (c_up * (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d)) *
        volume (ballSet d 1) := by
    calc ENNReal.ofReal (c_low * ((F.card : ℝ) * (1 / (N : ℝ)) ^ d)) * volume (ballSet d 1)
        = ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ)) ^ d) *
            (ENNReal.ofReal c_low * volume (ballSet d 1)) := by
          rw [ENNReal.ofReal_mul hc_low.le]; ring
      _ ≤ (ENNReal.ofReal c_up * volume (ballSet d 1)) *
            ENNReal.ofReal (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d) :=
          mul_le_mul' hF hS
      _ = ENNReal.ofReal (c_up * (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d)) *
            volume (ballSet d 1) := by
          rw [ENNReal.ofReal_mul hc_up]; ring
  have h2 : ENNReal.ofReal (c_low * ((F.card : ℝ) * (1 / (N : ℝ)) ^ d)) ≤
      ENNReal.ofReal (c_up * (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d)) :=
    (ENNReal.mul_le_mul_iff_left hVpos hVtop).mp h1
  have h3 : c_low * ((F.card : ℝ) * (1 / (N : ℝ)) ^ d) ≤
      c_up * (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have h4 : c_low * (F.card : ℝ) ≤ c_up * ((latticeBall d N).card : ℝ) := by
    have : (c_low * (F.card : ℝ)) * (1 / (N : ℝ)) ^ d ≤
        (c_up * ((latticeBall d N).card : ℝ)) * (1 / (N : ℝ)) ^ d := by linarith
    exact le_of_mul_le_mul_right this hNpow
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_low]
  linarith

/- ### Section 5: The Finite Bollobás–Erdős Graph on `S ⊕ S` -/

abbrev BEVert (d N : ℕ) := {v : Fin d → ℤ // v ∈ latticeBall d N} ⊕ {v : Fin d → ℤ // v ∈ latticeBall d N}

def beGraph (d N : ℕ) (μ : ℝ) : SimpleGraph (BEVert d N) where
  Adj x y := match x, y with
    | .inl u, .inl v => (2 - μ) ^ 2 < sqNorm (gridPt N u.1 - gridPt N v.1)
    | .inr u, .inr v => (2 - μ) ^ 2 < sqNorm (gridPt N u.1 - gridPt N v.1)
    | .inl a, .inr b => 2 * μ < dot (gridPt N a.1) (gridPt N b.1)
    | .inr b, .inl a => 2 * μ < dot (gridPt N a.1) (gridPt N b.1)
  symm := ⟨by
    rintro (u | u) (v | v) h <;> simp only at h ⊢
    · rwa [sqNorm_sub_comm]
    · exact h
    · exact h
    · rwa [sqNorm_sub_comm]⟩
  loopless := ⟨by
    rintro (u | u) h <;> simp only [sub_self, sqNorm_zero] at h <;> nlinarith⟩

lemma beGraph_no_triangle_left {d N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ ≤ 1 / 4)
    {u v w : {x : Fin d → ℤ // x ∈ latticeBall d N}}
    (huv : (beGraph d N μ).Adj (.inl u) (.inl v))
    (hvw : (beGraph d N μ).Adj (.inl v) (.inl w))
    (hwu : (beGraph d N μ).Adj (.inl w) (.inl u)) : False := by
  simp only [beGraph] at huv hvw hwu
  have hid := triangle_sqNorm_id (gridPt N u.1) (gridPt N v.1) (gridPt N w.1)
  have hu := sqNorm_gridPt_le_one hN u.2
  have hv := sqNorm_gridPt_le_one hN v.2
  have hw := sqNorm_gridPt_le_one hN w.2
  have hnn := sqNorm_nonneg (gridPt N u.1 + gridPt N v.1 + gridPt N w.1)
  nlinarith

lemma beGraph_no_triangle_right {d N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ : μ ≤ 1 / 4)
    {u v w : {x : Fin d → ℤ // x ∈ latticeBall d N}}
    (huv : (beGraph d N μ).Adj (.inr u) (.inr v))
    (hvw : (beGraph d N μ).Adj (.inr v) (.inr w))
    (hwu : (beGraph d N μ).Adj (.inr w) (.inr u)) : False := by
  simp only [beGraph] at huv hvw hwu
  have hid := triangle_sqNorm_id (gridPt N u.1) (gridPt N v.1) (gridPt N w.1)
  have hu := sqNorm_gridPt_le_one hN u.2
  have hv := sqNorm_gridPt_le_one hN v.2
  have hw := sqNorm_gridPt_le_one hN w.2
  have hnn := sqNorm_nonneg (gridPt N u.1 + gridPt N v.1 + gridPt N w.1)
  nlinarith

lemma beGraph_no_two_two {d N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ0 : 0 < μ)
    {a₁ a₂ b₁ b₂ : {x : Fin d → ℤ // x ∈ latticeBall d N}}
    (ha : (beGraph d N μ).Adj (.inl a₁) (.inl a₂))
    (hb : (beGraph d N μ).Adj (.inr b₁) (.inr b₂))
    (h11 : (beGraph d N μ).Adj (.inl a₁) (.inr b₁))
    (h12 : (beGraph d N μ).Adj (.inl a₁) (.inr b₂))
    (h21 : (beGraph d N μ).Adj (.inl a₂) (.inr b₁))
    (h22 : (beGraph d N μ).Adj (.inl a₂) (.inr b₂)) : False := by
  simp only [beGraph] at ha hb h11 h12 h21 h22
  have hpa := parallelogram (gridPt N a₁.1) (gridPt N a₂.1)
  have hpb := parallelogram (gridPt N b₁.1) (gridPt N b₂.1)
  have ha_sum : sqNorm (gridPt N a₁.1 + gridPt N a₂.1) < 4 * μ := by
    have := sqNorm_gridPt_le_one hN a₁.2
    have := sqNorm_gridPt_le_one hN a₂.2
    nlinarith
  have hb_sum : sqNorm (gridPt N b₁.1 + gridPt N b₂.1) < 4 * μ := by
    have := sqNorm_gridPt_le_one hN b₁.2
    have := sqNorm_gridPt_le_one hN b₂.2
    nlinarith
  have hdot_big : 8 * μ < dot (gridPt N a₁.1 + gridPt N a₂.1) (gridPt N b₁.1 + gridPt N b₂.1) := by
    rw [dot_add_left, dot_add_right, dot_add_right]
    linarith
  have hcs := dot_sq_le (gridPt N a₁.1 + gridPt N a₂.1) (gridPt N b₁.1 + gridPt N b₂.1)
  have ha_nn := sqNorm_nonneg (gridPt N a₁.1 + gridPt N a₂.1)
  have hb_nn := sqNorm_nonneg (gridPt N b₁.1 + gridPt N b₂.1)
  nlinarith

lemma beGraph_cliqueFree {d N : ℕ} (hN : 0 < N) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 4) :
    (beGraph d N μ).CliqueFree 4 := by
  intro s hs
  have hcard : s.card = 4 := hs.2
  have hsum : s.toLeft.card + s.toRight.card = 4 := by
    rw [Finset.card_toLeft_add_card_toRight, hcard]
  have hcl := hs.1
  by_cases hL3 : 3 ≤ s.toLeft.card
  · obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hL3
    rw [Finset.card_eq_three] at htcard
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := htcard
    have hu : Sum.inl u ∈ s := Finset.mem_toLeft.mp (htsub (by simp))
    have hv : Sum.inl v ∈ s := Finset.mem_toLeft.mp (htsub (by simp))
    have hw : Sum.inl w ∈ s := Finset.mem_toLeft.mp (htsub (by simp))
    exact beGraph_no_triangle_left hN hμ
      (hcl hu hv (by simp [huv])) (hcl hv hw (by simp [hvw])) (hcl hw hu (by simp [huw.symm]))
  · by_cases hR3 : 3 ≤ s.toRight.card
    · obtain ⟨t, htsub, htcard⟩ := Finset.exists_subset_card_eq hR3
      rw [Finset.card_eq_three] at htcard
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := htcard
      have hu : Sum.inr u ∈ s := Finset.mem_toRight.mp (htsub (by simp))
      have hv : Sum.inr v ∈ s := Finset.mem_toRight.mp (htsub (by simp))
      have hw : Sum.inr w ∈ s := Finset.mem_toRight.mp (htsub (by simp))
      exact beGraph_no_triangle_right hN hμ
        (hcl hu hv (by simp [huv])) (hcl hv hw (by simp [hvw])) (hcl hw hu (by simp [huw.symm]))
    · have hL2 : s.toLeft.card = 2 := by omega
      have hR2 : s.toRight.card = 2 := by omega
      rw [Finset.card_eq_two] at hL2 hR2
      obtain ⟨a₁, a₂, ha12, hLeq⟩ := hL2
      obtain ⟨b₁, b₂, hb12, hReq⟩ := hR2
      have ha1 : Sum.inl a₁ ∈ s := Finset.mem_toLeft.mp (by rw [hLeq]; simp)
      have ha2 : Sum.inl a₂ ∈ s := Finset.mem_toLeft.mp (by rw [hLeq]; simp)
      have hb1 : Sum.inr b₁ ∈ s := Finset.mem_toRight.mp (by rw [hReq]; simp)
      have hb2 : Sum.inr b₂ ∈ s := Finset.mem_toRight.mp (by rw [hReq]; simp)
      exact beGraph_no_two_two hN hμ0
        (hcl ha1 ha2 (by simp [ha12]))
        (hcl hb1 hb2 (by simp [hb12]))
        (hcl ha1 hb1 (by simp))
        (hcl ha1 hb2 (by simp))
        (hcl ha2 hb1 (by simp))
        (hcl ha2 hb2 (by simp))

lemma indep_one_side_bound {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 4)
    (hgrid1 : Real.sqrt d / (N : ℝ) ≤ μ / 2)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt d / (N : ℝ)) ^ d)
    (hsub_pos : 0 < 1 - Real.sqrt d / (N : ℝ))
    {I : Finset (Fin d → ℤ)}
    (hI_diam : ∀ u ∈ I, ∀ v ∈ I, sqNorm (gridPt N u - gridPt N v) ≤ (2 - μ) ^ 2) :
    (I.card : ℝ) ≤ 2 * (1 - μ / 4) ^ d * ((latticeBall d N).card : ℝ) := by
  by_cases hI_empty : I = ∅
  · subst hI_empty
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 1 - μ / 4 := by linarith
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let L₁ : List (Box d) := I.toList.map (gridCube N hN)
  let L₂ : List (Box d) := I.toList.map (negGridCube N hN)
  have hne₁ : L₁ ≠ [] := by
    simp [L₁, Finset.toList_eq_nil, hI_empty]
  have hne₂ : L₂ ≠ [] := by
    simp [L₂, Finset.toList_eq_nil, hI_empty]
  have hp₁ : L₁.Pairwise fun A B => Disjoint A.set B.set := by
    rw [List.pairwise_map]
    exact I.nodup_toList.imp fun h => disjoint_gridCube hN h
  have hp₂ : L₂.Pairwise fun A B => Disjoint A.set B.set := by
    rw [List.pairwise_map]
    exact I.nodup_toList.imp fun h => disjoint_negGridCube hN h
  have hvol₁ : Box.listVol L₁ = (I.card : ℝ) * (1 / (N : ℝ)) ^ d := by
    simp only [Box.listVol, L₁, List.map_map, Function.comp_def, gridCube_vol, List.map_const',
      List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
  have hvol₂ : Box.listVol L₂ = (I.card : ℝ) * (1 / (N : ℝ)) ^ d := by
    simp only [Box.listVol, L₂, List.map_map, Function.comp_def, negGridCube_vol, List.map_const',
      List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
  have hbm := Box.hadwiger_ohmann hd (L₁.length + L₂.length) L₁ L₂ le_rfl hne₁ hne₂ hp₁ hp₂
  have hsub : Box.boxSumSet L₁ L₂ ⊆ ballSet d (2 - μ / 2) := by
    intro z hz
    simp only [Box.boxSumSet, Set.mem_iUnion] at hz
    obtain ⟨A, hA, B, hB, hzAB⟩ := hz
    obtain ⟨u, huL, rfl⟩ := List.mem_map.mp hA
    obtain ⟨v, hvL, rfl⟩ := List.mem_map.mp hB
    have hu : u ∈ I := Finset.mem_toList.mp huL
    have hv : v ∈ I := Finset.mem_toList.mp hvL
    let δ : Fin d → ℝ := z - (gridPt N u - gridPt N v)
    have hδ : sqNorm δ ≤ (d : ℝ) / (N : ℝ) ^ 2 := by
      simp only [sqNorm, δ, Pi.sub_apply, gridPt]
      have hcoord : ∀ i : Fin d, (z i - ((u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ))) ^ 2 ≤
          (1 / (N : ℝ)) ^ 2 := fun i => by
        have hi := hzAB i trivial
        simp only [Box.add, gridCube, negGridCube, Pi.add_apply, Set.mem_Ioo] at hi
        have hlo : (u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ) - 1 / (N : ℝ) < z i := by
          have : (u i : ℝ) / (N : ℝ) + -(((v i : ℝ) + 1) / (N : ℝ)) =
              (u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ) - 1 / (N : ℝ) := by ring
          linarith [hi.1]
        have hhi : z i < (u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          have : ((u i : ℝ) + 1) / (N : ℝ) + -((v i : ℝ) / (N : ℝ)) =
              (u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
          linarith [hi.2]
        nlinarith
      calc ∑ i : Fin d, (z i - ((u i : ℝ) / (N : ℝ) - (v i : ℝ) / (N : ℝ))) ^ 2
          ≤ ∑ _i : Fin d, (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
        _ = (d : ℝ) / (N : ℝ) ^ 2 := by simp [div_eq_mul_inv, mul_comm]
    have htri : Real.sqrt (sqNorm z) ≤
        Real.sqrt (sqNorm (gridPt N u - gridPt N v)) + Real.sqrt (sqNorm δ) := by
      have : (gridPt N u - gridPt N v) + δ = z := by simp [δ]
      simpa [this] using sqrt_sqNorm_add_le (gridPt N u - gridPt N v) δ
    have h1 : Real.sqrt (sqNorm (gridPt N u - gridPt N v)) ≤ 2 - μ :=
      (Real.sqrt_le_left (by linarith)).mpr (hI_diam u hu v hv)
    have h2 : Real.sqrt (sqNorm δ) ≤ Real.sqrt d / (N : ℝ) := by
      calc Real.sqrt (sqNorm δ)
          ≤ Real.sqrt ((d : ℝ) / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt hδ
        _ = Real.sqrt d / (N : ℝ) := by
            rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]
    have hle : Real.sqrt (sqNorm z) ≤ 2 - μ / 2 := by linarith
    exact (Real.sqrt_le_left (by linarith)).mp hle
  have hV : (Box.listVol L₁ ^ ((d : ℝ)⁻¹) + Box.listVol L₂ ^ ((d : ℝ)⁻¹)) ^ d =
      2 ^ d * ((I.card : ℝ) * (1 / (N : ℝ)) ^ d) := by
    rw [hvol₁, hvol₂, ← two_mul, mul_pow, Box.rpow_inv_pow_eq hd (by positivity)]
  rw [hV] at hbm
  have hvol_le : ENNReal.ofReal (2 ^ d * ((I.card : ℝ) * (1 / (N : ℝ)) ^ d)) ≤
      ENNReal.ofReal ((2 - μ / 2) ^ d) * volume (ballSet d 1) := by
    calc ENNReal.ofReal (2 ^ d * ((I.card : ℝ) * (1 / (N : ℝ)) ^ d))
        ≤ volume (Box.boxSumSet L₁ L₂) := hbm
      _ ≤ volume (ballSet d (2 - μ / 2)) := measure_mono hsub
      _ = ENNReal.ofReal ((2 - μ / 2) ^ d) * volume (ballSet d 1) := volume_ballSet (by linarith)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hvol_div : ENNReal.ofReal ((I.card : ℝ) * (1 / (N : ℝ)) ^ d) ≤
      ENNReal.ofReal ((1 - μ / 4) ^ d) * volume (ballSet d 1) := by
    have heq : (2 - μ / 2) ^ d = 2 ^ d * (1 - μ / 4) ^ d := by
      rw [← mul_pow]; congr 1; ring
    rw [ENNReal.ofReal_mul h2pow_pos.le, heq, ENNReal.ofReal_mul h2pow_pos.le, mul_assoc] at hvol_le
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr h2pow_pos).ne'
      ENNReal.ofReal_ne_top).mp hvol_le
  have hS : ENNReal.ofReal (1 / 2 : ℝ) * volume (ballSet d 1) ≤
      ENNReal.ofReal (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hgrid2) le_rfl).trans
      (latticeBall_volume_lower hN hsub_pos)
  have hres := card_le_of_volume_le_ball hd hN (by norm_num : (0 : ℝ) < 1 / 2)
    (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - μ / 4) d) hS hvol_div
  have : (1 - μ / 4) ^ d / (1 / 2 : ℝ) = 2 * (1 - μ / 4) ^ d := by ring
  linarith

lemma beGraph_indepNum_bound {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 4)
    (hgrid1 : Real.sqrt d / (N : ℝ) ≤ μ / 2)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt d / (N : ℝ)) ^ d)
    (hsub_pos : 0 < 1 - Real.sqrt d / (N : ℝ)) :
    ((beGraph d N μ).indepNum : ℝ) ≤
      2 * (1 - μ / 4) ^ d * (Fintype.card (BEVert d N) : ℝ) := by
  obtain ⟨s, hs⟩ := (beGraph d N μ).exists_isNIndepSet_indepNum
  let IL : Finset (Fin d → ℤ) := s.toLeft.image Subtype.val
  let IR : Finset (Fin d → ℤ) := s.toRight.image Subtype.val
  have hIL_card : IL.card = s.toLeft.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hIR_card : IR.card = s.toRight.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hIL_diam : ∀ u ∈ IL, ∀ v ∈ IL, sqNorm (gridPt N u - gridPt N v) ≤ (2 - μ) ^ 2 := by
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    by_cases heq : u' = v'
    · subst heq; simp only [sub_self, sqNorm_zero]; positivity
    · have hnot := hs.1 (Finset.mem_toLeft.mp hu') (Finset.mem_toLeft.mp hv') (by simp [heq])
      simpa [beGraph] using hnot
  have hIR_diam : ∀ u ∈ IR, ∀ v ∈ IR, sqNorm (gridPt N u - gridPt N v) ≤ (2 - μ) ^ 2 := by
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    by_cases heq : u' = v'
    · subst heq; simp only [sub_self, sqNorm_zero]; positivity
    · have hnot := hs.1 (Finset.mem_toRight.mp hu') (Finset.mem_toRight.mp hv') (by simp [heq])
      simpa [beGraph] using hnot
  have hbL := indep_one_side_bound hd hN hμ0 hμ hgrid1 hgrid2 hsub_pos hIL_diam
  have hbR := indep_one_side_bound hd hN hμ0 hμ hgrid1 hgrid2 hsub_pos hIR_diam
  have hcard_s : (s.card : ℝ) = (IL.card : ℝ) + (IR.card : ℝ) := by
    rw [hIL_card, hIR_card]
    exact_mod_cast (Finset.card_toLeft_add_card_toRight (u := s)).symm
  have hcard_V : (Fintype.card (BEVert d N) : ℝ) = 2 * ((latticeBall d N).card : ℝ) := by
    simp only [BEVert, Fintype.card_sum, Fintype.card_coe]
    push_cast; ring
  rw [← hs.2, hcard_s, hcard_V]
  linarith

lemma small_norm_card_bound {d N : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hgrid1 : Real.sqrt d / (N : ℝ) ≤ 1 / 4)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt d / (N : ℝ)) ^ d)
    (hsub_pos : 0 < 1 - Real.sqrt d / (N : ℝ)) :
    (((latticeBall d N).filter fun v => sqNorm (gridPt N v) < 1 / 4).card : ℝ) ≤
      2 * (3 / 4 : ℝ) ^ d * ((latticeBall d N).card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let F := (latticeBall d N).filter fun v => sqNorm (gridPt N v) < 1 / 4
  have hsub : (⋃ v ∈ F, (gridCube N hN v).set) ⊆ ballSet d (3 / 4) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hvF, hxv⟩ := hx
    have hv_small : sqNorm (gridPt N v) < 1 / 4 := (Finset.mem_filter.mp hvF).2
    have htri : Real.sqrt (sqNorm x) ≤
        Real.sqrt (sqNorm (gridPt N v)) + Real.sqrt (sqNorm (x - gridPt N v)) := by
      simpa [add_sub_cancel] using sqrt_sqNorm_add_le (gridPt N v) (x - gridPt N v)
    have h1 : Real.sqrt (sqNorm (gridPt N v)) ≤ 1 / 2 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    have h2 : Real.sqrt (sqNorm (x - gridPt N v)) ≤ Real.sqrt d / (N : ℝ) := by
      calc Real.sqrt (sqNorm (x - gridPt N v))
          ≤ Real.sqrt ((d : ℝ) / (N : ℝ) ^ 2) := Real.sqrt_le_sqrt (sqNorm_sub_gridPt_le hN hxv)
        _ = Real.sqrt d / (N : ℝ) := by
            rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]
    have hle : Real.sqrt (sqNorm x) ≤ 3 / 4 := by linarith
    exact (Real.sqrt_le_left (by norm_num)).mp hle
  have hF : ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ)) ^ d) ≤
      ENNReal.ofReal ((3 / 4 : ℝ) ^ d) * volume (ballSet d 1) := by
    rw [← volume_biUnion_gridCube hN F, ← volume_ballSet (by norm_num : (0 : ℝ) < 3 / 4)]
    exact measure_mono hsub
  have hS : ENNReal.ofReal (1 / 2 : ℝ) * volume (ballSet d 1) ≤
      ENNReal.ofReal (((latticeBall d N).card : ℝ) * (1 / (N : ℝ)) ^ d) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hgrid2) le_rfl).trans
      (latticeBall_volume_lower hN hsub_pos)
  have hres := card_le_of_volume_le_ball hd hN (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity) hS hF
  have : (3 / 4 : ℝ) ^ d / (1 / 2 : ℝ) = 2 * (3 / 4 : ℝ) ^ d := by ring
  linarith

lemma slab_card_bound {k N : ℕ} (hk : 1 ≤ k) (hN : 0 < N)
    {μ : ℝ} (hμ0 : 0 < μ)
    (hgrid1 : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ μ)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ (k + 1))
    (hsub_pos : 0 < 1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ))
    (hR_bound : (1 + Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ k ≤ 2)
    {a : Fin (k + 1) → ℤ} (ha : (1 / 4 : ℝ) ≤ sqNorm (gridPt N a)) :
    (((latticeBall (k + 1) N).filter fun v => |dot (gridPt N a) (gridPt N v)| ≤ 2 * μ).card : ℝ) ≤
      40 * μ * Real.sqrt (2 * (k + 1 : ℝ)) * ((latticeBall (k + 1) N).card : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := Real.sqrt (sqNorm (gridPt N a))
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    have : (1 / 2 : ℝ) ^ 2 ≤ sqNorm (gridPt N a) := by linarith
    exact Real.le_sqrt_of_sq_le this
  have hr_pos : 0 < r := by linarith
  let u : Fin (k + 1) → ℝ := r⁻¹ • gridPt N a
  have hu : sqNorm u = 1 := by
    rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _)]
    exact inv_mul_cancel₀ (by positivity)
  let R : ℝ := 1 + Real.sqrt (k + 1 : ℕ) / (N : ℝ)
  have hR_pos : 0 < R := by positivity
  let F := (latticeBall (k + 1) N).filter fun v => |dot (gridPt N a) (gridPt N v)| ≤ 2 * μ
  have hsub : (⋃ v ∈ F, (gridCube N hN v).set) ⊆
      {x : Fin (k + 1) → ℝ | sqNorm x ≤ R ^ 2 ∧ |dot u x| ≤ 5 * μ} := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hvF, hxv⟩ := hx
    obtain ⟨hvS, hvdot⟩ := Finset.mem_filter.mp hvF
    have hdiff : Real.sqrt (sqNorm (x - gridPt N v)) ≤ Real.sqrt (k + 1 : ℕ) / (N : ℝ) := by
      calc Real.sqrt (sqNorm (x - gridPt N v))
          ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (sqNorm_sub_gridPt_le hN hxv)
        _ = Real.sqrt (k + 1 : ℕ) / (N : ℝ) := by
            rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hNpos.le]
    refine ⟨?_, ?_⟩
    · have htri : Real.sqrt (sqNorm x) ≤
          Real.sqrt (sqNorm (gridPt N v)) + Real.sqrt (sqNorm (x - gridPt N v)) := by
        simpa [add_sub_cancel] using sqrt_sqNorm_add_le (gridPt N v) (x - gridPt N v)
      have hv1 : Real.sqrt (sqNorm (gridPt N v)) ≤ 1 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by linarith [sqNorm_gridPt_le_one hN hvS])
      have hle : Real.sqrt (sqNorm x) ≤ R := by simp only [R]; linarith
      exact (Real.sqrt_le_left hR_pos.le).mp hle
    · have hdot1 : |dot u (gridPt N v)| ≤ 4 * μ := by
        rw [dot_smul_left, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_le_iff₀ hr_pos]
        nlinarith
      have hdot2 : |dot u (x - gridPt N v)| ≤ Real.sqrt (k + 1 : ℕ) / (N : ℝ) := by
        have hcs := abs_dot_le u (x - gridPt N v)
        rw [hu, Real.sqrt_one, one_mul] at hcs
        exact hcs.trans hdiff
      have hsplit : dot u x = dot u (gridPt N v) + dot u (x - gridPt N v) := by
        rw [← dot_add_right, add_sub_cancel]
      rw [hsplit]
      have htri := abs_add_le (dot u (gridPt N v)) (dot u (x - gridPt N v))
      linarith
  have hF : ENNReal.ofReal ((F.card : ℝ) * (1 / (N : ℝ)) ^ (k + 1)) ≤
      ENNReal.ofReal (20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * volume (ballSet (k + 1) 1) := by
    rw [← volume_biUnion_gridCube hN F]
    calc volume (⋃ v ∈ F, (gridCube N hN v).set)
        ≤ volume {x : Fin (k + 1) → ℝ | sqNorm x ≤ R ^ 2 ∧ |dot u x| ≤ 5 * μ} := measure_mono hsub
      _ ≤ ENNReal.ofReal (2 * (5 * μ) * R ^ k * Real.sqrt (2 * (k + 1 : ℝ))) *
            volume (ballSet (k + 1) 1) := volume_slab_le hk hu hR_pos (by positivity)
      _ ≤ ENNReal.ofReal (20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) *
            volume (ballSet (k + 1) 1) := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
          have hsq : 0 ≤ Real.sqrt (2 * (k + 1 : ℝ)) := by positivity
          have : 2 * (5 * μ) * R ^ k ≤ 20 * μ := by nlinarith
          nlinarith
  have hS : ENNReal.ofReal (1 / 2 : ℝ) * volume (ballSet (k + 1) 1) ≤
      ENNReal.ofReal (((latticeBall (k + 1) N).card : ℝ) * (1 / (N : ℝ)) ^ (k + 1)) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hgrid2) le_rfl).trans
      (latticeBall_volume_lower hN hsub_pos)
  have hres := card_le_of_volume_le_ball (Nat.succ_pos k) hN (by norm_num : (0 : ℝ) < 1 / 2)
    (by positivity) hS hF
  have : 20 * μ * Real.sqrt (2 * (k + 1 : ℝ)) / (1 / 2 : ℝ) =
      40 * μ * Real.sqrt (2 * (k + 1 : ℝ)) := by ring
  linarith

lemma pos_dot_card_bound {k N : ℕ} (hk : 1 ≤ k) (hN : 0 < N)
    {μ : ℝ} (hμ0 : 0 < μ)
    (hgrid1 : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ μ)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ (k + 1))
    (hsub_pos : 0 < 1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ))
    (hR_bound : (1 + Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ k ≤ 2)
    {a : Fin (k + 1) → ℤ} (ha : (1 / 4 : ℝ) ≤ sqNorm (gridPt N a)) :
    (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * ((latticeBall (k + 1) N).card : ℝ) ≤
      (((latticeBall (k + 1) N).filter fun v => 2 * μ < dot (gridPt N a) (gridPt N v)).card : ℝ) := by
  let S := latticeBall (k + 1) N
  let P := S.filter fun v => 2 * μ < dot (gridPt N a) (gridPt N v)
  let Q := S.filter fun v => dot (gridPt N a) (gridPt N v) < -(2 * μ)
  let M := S.filter fun v => |dot (gridPt N a) (gridPt N v)| ≤ 2 * μ
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun v _ => -v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨hvS, hvdot⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨neg_mem_latticeBall hvS, by rw [gridPt_neg, dot_neg_right]; linarith⟩
    · intro u _ v _ huv; exact neg_inj.mp huv
    · intro v hv
      obtain ⟨hvS, hvdot⟩ := Finset.mem_filter.mp hv
      refine ⟨-v, Finset.mem_filter.mpr ⟨neg_mem_latticeBall hvS, ?_⟩, neg_neg v⟩
      rw [gridPt_neg, dot_neg_right]; linarith
  have hcov : S ⊆ P ∪ Q ∪ M := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_filter, P, Q, M]
    by_cases h1 : 2 * μ < dot (gridPt N a) (gridPt N v)
    · exact Or.inl (Or.inl ⟨hv, h1⟩)
    · by_cases h2 : dot (gridPt N a) (gridPt N v) < -(2 * μ)
      · exact Or.inl (Or.inr ⟨hv, h2⟩)
      · exact Or.inr ⟨hv, abs_le.mpr ⟨not_lt.mp h2, not_lt.mp h1⟩⟩
  have hcard : S.card ≤ P.card + Q.card + M.card := by
    calc S.card ≤ (P ∪ Q ∪ M).card := Finset.card_le_card hcov
      _ ≤ (P ∪ Q).card + M.card := Finset.card_union_le _ _
      _ ≤ P.card + Q.card + M.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcardR : (S.card : ℝ) ≤ 2 * (P.card : ℝ) + (M.card : ℝ) := by
    rw [← hPQ] at hcard
    have : (S.card : ℝ) ≤ (P.card : ℝ) + (P.card : ℝ) + (M.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hM := slab_card_bound hk hN hμ0 hgrid1 hgrid2 hsub_pos hR_bound ha
  linarith

lemma beGraph_edgeFinset_lower {k N : ℕ} (hk : 1 ≤ k) (hN : 0 < N)
    {μ : ℝ} (hμ0 : 0 < μ)
    (hgrid_quarter : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ 1 / 4)
    (hgrid1 : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ μ)
    (hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ (k + 1))
    (hsub_pos : 0 < 1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ))
    (hR_bound : (1 + Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ k ≤ 2)
    (hc_pos : 0 ≤ 1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) :
    (1 - 2 * (3 / 4 : ℝ) ^ (k + 1)) * (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) *
      ((latticeBall (k + 1) N).card : ℝ) ^ 2 ≤ ((beGraph (k + 1) N μ).edgeFinset.card : ℝ) := by
  let S := latticeBall (k + 1) N
  let Sbig := S.filter fun a => (1 / 4 : ℝ) ≤ sqNorm (gridPt N a)
  let Ssmall := S.filter fun a => sqNorm (gridPt N a) < 1 / 4
  have hpart : S.card = Sbig.card + Ssmall.card := by
    have hdisj : Disjoint Sbig Ssmall := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have h1 := (Finset.mem_filter.mp ha1).2
      have h2 := (Finset.mem_filter.mp ha2).2
      linarith
    have hunion : Sbig ∪ Ssmall = S := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Sbig, Ssmall]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hc : (1 / 4 : ℝ) ≤ sqNorm (gridPt N a)
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, not_le.mp hc⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  let pairs : Finset ((Fin (k + 1) → ℤ) × (Fin (k + 1) → ℤ)) :=
    (Sbig ×ˢ S).filter fun p => 2 * μ < dot (gridPt N p.1) (gridPt N p.2)
  have hpairs_card : pairs.card =
      ∑ a ∈ Sbig, (S.filter fun b => 2 * μ < dot (gridPt N a) (gridPt N b)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  have hpairs_le : pairs.card ≤ (beGraph (k + 1) N μ).edgeFinset.card := by
    let f : (Fin (k + 1) → ℤ) × (Fin (k + 1) → ℤ) → Sym2 (BEVert (k + 1) N) :=
      fun p =>
        if h : p.1 ∈ S ∧ p.2 ∈ S then s(Sum.inl ⟨p.1, h.1⟩, Sum.inr ⟨p.2, h.2⟩)
        else s(Sum.inl ⟨0, zero_mem_latticeBall _ _⟩, Sum.inl ⟨0, zero_mem_latticeBall _ _⟩)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hab, hdot⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hbS⟩ := Finset.mem_product.mp hab
      have haS : a ∈ S := (Finset.mem_filter.mp ha).1
      simp only [f, dif_pos (And.intro haS hbS), Finset.mem_coe, mem_edgeFinset]
      exact hdot
    · rintro ⟨a₁, b₁⟩ hp ⟨a₂, b₂⟩ hq hf
      obtain ⟨hab₁, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha₁, hb₁S⟩ := Finset.mem_product.mp hab₁
      have ha₁S : a₁ ∈ S := (Finset.mem_filter.mp ha₁).1
      obtain ⟨hab₂, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha₂, hb₂S⟩ := Finset.mem_product.mp hab₂
      have ha₂S : a₂ ∈ S := (Finset.mem_filter.mp ha₂).1
      simp only [f, dif_pos (And.intro ha₁S hb₁S), dif_pos (And.intro ha₂S hb₂S), Sym2.eq_iff] at hf
      rcases hf with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have he1 : a₁ = a₂ := congrArg Subtype.val (Sum.inl.inj h1)
        have he2 : b₁ = b₂ := congrArg Subtype.val (Sum.inr.inj h2)
        exact Prod.ext he1 he2
      · cases h1
  have hsum_lower : (Sbig.card : ℝ) * (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * (S.card : ℝ) ≤
      (pairs.card : ℝ) := by
    rw [hpairs_card, Nat.cast_sum]
    calc (Sbig.card : ℝ) * (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * (S.card : ℝ)
        = ∑ _a ∈ Sbig, (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * (S.card : ℝ) := by
          simp [mul_assoc]
      _ ≤ ∑ a ∈ Sbig, ((S.filter fun b => 2 * μ < dot (gridPt N a) (gridPt N b)).card : ℝ) :=
          Finset.sum_le_sum fun a ha =>
            pos_dot_card_bound hk hN hμ0 hgrid1 hgrid2 hsub_pos hR_bound (Finset.mem_filter.mp ha).2
  have hsmall := small_norm_card_bound (Nat.succ_pos k) hN hgrid_quarter hgrid2 hsub_pos
  simp only [Nat.succ_eq_add_one] at hsmall
  have hbig_lower : (1 - 2 * (3 / 4 : ℝ) ^ (k + 1)) * (S.card : ℝ) ≤ (Sbig.card : ℝ) := by
    have hpartR : (S.card : ℝ) = (Sbig.card : ℝ) + (Ssmall.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hpairs_leR : (pairs.card : ℝ) ≤ ((beGraph (k + 1) N μ).edgeFinset.card : ℝ) := by
    exact_mod_cast hpairs_le
  have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hmul : (1 - 2 * (3 / 4 : ℝ) ^ (k + 1)) * (S.card : ℝ) *
      ((1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * (S.card : ℝ)) ≤
      (Sbig.card : ℝ) * ((1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) * (S.card : ℝ)) :=
    mul_le_mul_of_nonneg_right hbig_lower (mul_nonneg hc_pos hS_nn)
  nlinarith

/- ### Section 6: Explicit Lattice-Ball Seed and Direct Modular Blowup on Fin n -/

lemma iso_card_edgeFinset {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  have h1 : Fintype.card G.Dart = Fintype.card H.Dart :=
    Fintype.card_congr
      { toFun d := ⟨(e d.fst, e d.snd), e.map_rel_iff.mpr d.adj⟩
        invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_rel_iff.mpr d.adj⟩
        left_inv d := by ext <;> simp
        right_inv d := by ext <;> simp }
  rw [dart_card_eq_twice_card_edges, dart_card_eq_twice_card_edges] at h1
  omega

lemma exists_lattice_seed {gap alpha : ℝ} (hGap : 0 < gap) (hAlpha : 0 < alpha) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      0 < m ∧
      G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ alpha * (m : ℝ) ∧
      (1 / 8 - gap) * (m : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) := by
  obtain ⟨t, ht⟩ := exists_nat_ge (max 100 (max (8 / alpha) (200 / gap)))
  have ht100_R : (100 : ℝ) ≤ (t : ℝ) := (le_max_left _ _).trans ht
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have htAlpha : 8 / alpha ≤ (t : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htGap : 200 / gap ≤ (t : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  let d : ℕ := t ^ 4
  have hd_ge : 16 ≤ d := by
    have : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left ht2 4
    omega
  let k : ℕ := d - 1
  have hk1 : 1 ≤ k := by omega
  have hdk : k + 1 = d := by omega
  let μ : ℝ := 1 / (t : ℝ) ^ 3
  have hμ0 : 0 < μ := by positivity
  have hμ_le : μ ≤ 1 / 4 := by
    have h8 : (8 : ℝ) ≤ (t : ℝ) ^ 3 := by
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ (t : ℝ)) 3
      norm_num at h3
      exact h3
    have : 1 / (t : ℝ) ^ 3 ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    linarith
  let N : ℕ := 8 * d ^ 2 * t ^ 3
  have hN : 0 < N := by positivity
  have hsqrt_d : Real.sqrt (d : ℝ) = (t : ℝ) ^ 2 := by
    have hd_eq : (d : ℝ) = ((t : ℝ) ^ 2) ^ 2 := by simp only [d]; push_cast; ring
    rw [hd_eq, Real.sqrt_sq (by positivity)]
  have hgrid_eq : Real.sqrt (d : ℝ) / (N : ℝ) = 1 / (8 * (t : ℝ) ^ 9) := by
    rw [hsqrt_d]
    simp only [N, d]
    push_cast
    field_simp [ht_pos.ne']
  have hgrid_le_mu2 : Real.sqrt (d : ℝ) / (N : ℝ) ≤ μ / 2 := by
    rw [hgrid_eq]
    simp only [μ]
    have hpow : (t : ℝ) ^ 3 ≤ 4 * (t : ℝ) ^ 9 := by
      have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 6 := one_le_pow₀ (by linarith)
      nlinarith [pow_pos ht_pos 3]
    rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
    linarith
  have hgrid_le_mu : Real.sqrt (d : ℝ) / (N : ℝ) ≤ μ := hgrid_le_mu2.trans (by linarith)
  have hgrid_le_q : Real.sqrt (d : ℝ) / (N : ℝ) ≤ 1 / 4 := hgrid_le_mu.trans hμ_le
  have hgrid_le_inv4d : Real.sqrt (d : ℝ) / (N : ℝ) ≤ 1 / (4 * (d : ℝ)) := by
    rw [hgrid_eq]
    have hdR : (d : ℝ) = (t : ℝ) ^ 4 := by simp [d]
    rw [hdR, one_div_le_one_div (by positivity) (by positivity)]
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    nlinarith [pow_pos ht_pos 4]
  have hd_grid : (d : ℝ) * (Real.sqrt (d : ℝ) / (N : ℝ)) ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hgrid_le_inv4d (Nat.cast_nonneg d)
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    have heq : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by field_simp [hd0]
    linarith
  have hsub_pos : 0 < 1 - Real.sqrt (d : ℝ) / (N : ℝ) := by linarith
  have hgrid2 : (1 / 2 : ℝ) ≤ (1 - Real.sqrt (d : ℝ) / (N : ℝ)) ^ d := by
    have h1 : (-2 : ℝ) ≤ -(Real.sqrt (d : ℝ) / (N : ℝ)) := by linarith
    have h2 := one_add_mul_le_pow h1 d
    have heq : 1 + -(Real.sqrt (d : ℝ) / (N : ℝ)) = 1 - Real.sqrt (d : ℝ) / (N : ℝ) := by ring
    rw [heq] at h2
    linarith
  have hR_bound : (1 + Real.sqrt (d : ℝ) / (N : ℝ)) ^ k ≤ 2 := by
    have h1 : 1 + Real.sqrt (d : ℝ) / (N : ℝ) ≤ Real.exp (Real.sqrt (d : ℝ) / (N : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (Real.sqrt (d : ℝ) / (N : ℝ))
    have h2 : (1 + Real.sqrt (d : ℝ) / (N : ℝ)) ^ k ≤
        Real.exp ((k : ℝ) * (Real.sqrt (d : ℝ) / (N : ℝ))) := by
      calc (1 + Real.sqrt (d : ℝ) / (N : ℝ)) ^ k
          ≤ (Real.exp (Real.sqrt (d : ℝ) / (N : ℝ))) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (Real.sqrt (d : ℝ) / (N : ℝ))) := (Real.exp_nat_mul _ k).symm
    have h3 : (k : ℝ) * (Real.sqrt (d : ℝ) / (N : ℝ)) ≤ 1 / 4 := by
      have hk_le : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show k ≤ d by omega)
      nlinarith [show 0 ≤ Real.sqrt (d : ℝ) / (N : ℝ) by positivity]
    have h4 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hexp := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [Real.exp_neg] at hexp
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hexp hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans h4)
  have hsqrt_2d : Real.sqrt (2 * (d : ℝ)) ≤ 2 * (t : ℝ) ^ 2 := by
    have hdR : (d : ℝ) = (t : ℝ) ^ 4 := by simp [d]
    rw [Real.sqrt_le_left (by positivity), hdR]
    nlinarith [pow_pos ht_pos 4]
  have hmu_sqrt : 20 * μ * Real.sqrt (2 * (d : ℝ)) ≤ 40 / (t : ℝ) := by
    have h1 : 20 * μ * Real.sqrt (2 * (d : ℝ)) ≤ 20 * μ * (2 * (t : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_2d (by positivity)
    have h2 : 20 * μ * (2 * (t : ℝ) ^ 2) = 40 / (t : ℝ) := by
      simp only [μ]; field_simp [ht_pos.ne']; ring
    linarith
  have hc_pos : 0 ≤ 1 / 2 - 20 * μ * Real.sqrt (2 * (d : ℝ)) := by
    have : 40 / (t : ℝ) ≤ 40 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht100_R
    linarith
  -- Transfer the graph `beGraph (k + 1) N μ` to `Fin m`
  have hgrid_le_mu2' : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ μ / 2 := by simpa [hdk] using hgrid_le_mu2
  have hgrid_le_mu' : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ μ := by simpa [hdk] using hgrid_le_mu
  have hgrid_le_q' : Real.sqrt (k + 1 : ℕ) / (N : ℝ) ≤ 1 / 4 := by simpa [hdk] using hgrid_le_q
  have hgrid2' : (1 / 2 : ℝ) ≤ (1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ (k + 1) := by
    simpa [hdk] using hgrid2
  have hsub_pos' : 0 < 1 - Real.sqrt (k + 1 : ℕ) / (N : ℝ) := by simpa [hdk] using hsub_pos
  have hR_bound' : (1 + Real.sqrt (k + 1 : ℕ) / (N : ℝ)) ^ k ≤ 2 := by simpa [hdk] using hR_bound
  have hc_pos' : 0 ≤ 1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ)) := by
    have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hdk
    simpa [← this] using hc_pos
  let G0 := beGraph (k + 1) N μ
  let m : ℕ := Fintype.card (BEVert (k + 1) N)
  have hm_pos : 0 < m := by
    have h0 : 0 < (latticeBall (k + 1) N).card :=
      Finset.card_pos.mpr ⟨0, zero_mem_latticeBall _ _⟩
    simp only [m, Fintype.card_sum, Fintype.card_coe]
    omega
  let e : BEVert (k + 1) N ≃ Fin m := Fintype.equivFin (BEVert (k + 1) N)
  let G : SimpleGraph (Fin m) := G0.comap e.symm
  have iso : G0 ≃g G :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G] }
  refine ⟨m, G, hm_pos, ?_, ?_, ?_⟩
  · -- CliqueFree 4
    exact (beGraph_cliqueFree hN hμ0 hμ_le).comap iso.symm.isContained
  · -- Independence number bound
    have hG_indep_le : G.indepNum ≤ G0.indepNum := by
      rcases G.exists_isNIndepSet_indepNum with ⟨I, hI_indep, hI_card⟩
      have hImg_indep : G0.IsIndepSet (I.image e.symm : Set (BEVert (k + 1) N)) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with ⟨p, hp, rfl⟩
        rcases hy with ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun h => hxy (congrArg e.symm h)
        exact hI_indep hp hq hpq
      have hcard_eq : (I.image e.symm).card = I.card :=
        Finset.card_image_of_injective I e.symm.injective
      calc G.indepNum = I.card := hI_card.symm
        _ = (I.image e.symm).card := hcard_eq.symm
        _ ≤ G0.indepNum := hImg_indep.card_le_indepNum
    have hG0_indep := beGraph_indepNum_bound (Nat.succ_pos k) hN hμ0 hμ_le
      hgrid_le_mu2' hgrid2' hsub_pos'
    have hpow_le : (1 - μ / 4) ^ (k + 1) ≤ 4 / (t : ℝ) := by
      rw [hdk]
      have h1 : 1 - μ / 4 ≤ Real.exp (-(μ / 4)) := by
        have := Real.add_one_le_exp (-(μ / 4))
        linarith
      have h2 : (1 - μ / 4) ^ d ≤ Real.exp ((d : ℝ) * (-(μ / 4))) := by
        calc (1 - μ / 4) ^ d ≤ (Real.exp (-(μ / 4))) ^ d :=
              pow_le_pow_left₀ (by linarith) h1 d
          _ = Real.exp ((d : ℝ) * (-(μ / 4))) := (Real.exp_nat_mul _ d).symm
      have h3 : (d : ℝ) * (-(μ / 4)) = -((t : ℝ) / 4) := by
        simp only [d, μ]; push_cast; field_simp [ht_pos.ne']
      have h4 : Real.exp (-((t : ℝ) / 4)) ≤ 4 / (t : ℝ) := by
        rw [Real.exp_neg]
        have hexp : (t : ℝ) / 4 ≤ Real.exp ((t : ℝ) / 4) := by
          linarith [Real.add_one_le_exp ((t : ℝ) / 4)]
        have hpos : 0 < (t : ℝ) / 4 := by positivity
        calc (Real.exp ((t : ℝ) / 4))⁻¹ ≤ ((t : ℝ) / 4)⁻¹ :=
              inv_anti₀ hpos hexp
          _ = 4 / (t : ℝ) := by rw [inv_div]
      rw [h3] at h2
      exact h2.trans h4
    have h8t : 8 / (t : ℝ) ≤ alpha := by
      have := (div_le_iff₀ hAlpha).mp htAlpha
      rw [div_le_iff₀ ht_pos]; linarith
    have hindep_R : (G.indepNum : ℝ) ≤ (G0.indepNum : ℝ) := by exact_mod_cast hG_indep_le
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h24 : 2 * (4 / (t : ℝ)) = 8 / (t : ℝ) := by ring
    have hcoef : 2 * (1 - μ / 4) ^ (k + 1) ≤ alpha := by linarith
    calc (G.indepNum : ℝ) ≤ (G0.indepNum : ℝ) := hindep_R
      _ ≤ 2 * (1 - μ / 4) ^ (k + 1) * (m : ℝ) := hG0_indep
      _ ≤ alpha * (m : ℝ) := mul_le_mul_of_nonneg_right hcoef hm_nn
  · -- Edge count bound
    rw [← iso_card_edgeFinset iso]
    have hG0_edge := beGraph_edgeFinset_lower hk1 hN hμ0 hgrid_le_q' hgrid_le_mu'
      hgrid2' hsub_pos' hR_bound' hc_pos'
    have h34_le : (3 / 4 : ℝ) ^ (k + 1) ≤ 3 / (t : ℝ) := by
      rw [hdk]
      have htd : t ≤ d := by
        have h1 : t * 1 ≤ t * t ^ 3 := Nat.mul_le_mul_left t (Nat.one_le_pow 3 t (by omega))
        simpa [d, pow_succ'] using h1
      have h1 : (3 / 4 : ℝ) ^ d ≤ (3 / 4 : ℝ) ^ t :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) htd
      have h2 : (t : ℝ) / 3 ≤ (4 / 3 : ℝ) ^ t := by
        have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) t
        have heq : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
        rw [heq] at hb
        linarith
      have h3 : (3 / 4 : ℝ) ^ t ≤ 3 / (t : ℝ) := by
        have hinv : (3 / 4 : ℝ) ^ t = ((4 / 3 : ℝ) ^ t)⁻¹ := by
          rw [← inv_pow]; norm_num
        rw [hinv]
        calc ((4 / 3 : ℝ) ^ t)⁻¹ ≤ ((t : ℝ) / 3)⁻¹ := inv_anti₀ (by positivity) h2
          _ = 3 / (t : ℝ) := by rw [inv_div]
      exact h1.trans h3
    have hmu_sqrt' : 20 * μ * Real.sqrt (2 * (k + 1 : ℝ)) ≤ 40 / (t : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hdk
      simpa [← this] using hmu_sqrt
    have hprod_ge : 1 / 2 - 43 / (t : ℝ) ≤
        (1 - 2 * (3 / 4 : ℝ) ^ (k + 1)) * (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) := by
      have h23 : 2 * (3 / (t : ℝ)) = 6 / (t : ℝ) := by ring
      have h1 : 1 - 6 / (t : ℝ) ≤ 1 - 2 * (3 / 4 : ℝ) ^ (k + 1) := by linarith
      have h2 : 1 / 2 - 40 / (t : ℝ) ≤ 1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ)) := by linarith
      have h1_nn : 0 ≤ 1 - 6 / (t : ℝ) := by
        have : 6 / (t : ℝ) ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht100_R
        linarith
      have h2_nn : 0 ≤ 1 / 2 - 40 / (t : ℝ) := by
        have : 40 / (t : ℝ) ≤ 40 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht100_R
        linarith
      have hmul := mul_le_mul h1 h2 h2_nn (by linarith)
      have hexp : (1 - 6 / (t : ℝ)) * (1 / 2 - 40 / (t : ℝ)) =
          1 / 2 - 43 / (t : ℝ) + 240 / (t : ℝ) ^ 2 := by ring
      have h240 : 0 ≤ 240 / (t : ℝ) ^ 2 := by positivity
      linarith
    have hm_eq : (m : ℝ) = 2 * ((latticeBall (k + 1) N).card : ℝ) := by
      simp only [m, Fintype.card_sum, Fintype.card_coe]
      push_cast; ring
    have h43 : 43 / (4 * (t : ℝ)) ≤ gap := by
      have : 200 / (t : ℝ) ≤ gap := by
        have := (div_le_iff₀ hGap).mp htGap
        rw [div_le_iff₀ ht_pos]; linarith
      have : 43 / (4 * (t : ℝ)) ≤ 200 / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) ht_pos]; linarith
      linarith
    have hcoef_ge : 1 / 8 - gap ≤ (1 / 2 - 43 / (t : ℝ)) / 4 := by
      have : (1 / 2 - 43 / (t : ℝ)) / 4 = 1 / 8 - 43 / (4 * (t : ℝ)) := by ring
      linarith
    have hS2 : ((latticeBall (k + 1) N).card : ℝ) ^ 2 = (m : ℝ) ^ 2 / 4 := by
      rw [hm_eq]; ring
    calc (1 / 8 - gap) * (m : ℝ) ^ 2
        ≤ ((1 / 2 - 43 / (t : ℝ)) / 4) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_ge (sq_nonneg _)
      _ = (1 / 2 - 43 / (t : ℝ)) * ((latticeBall (k + 1) N).card : ℝ) ^ 2 := by rw [hS2]; ring
      _ ≤ (1 - 2 * (3 / 4 : ℝ) ^ (k + 1)) * (1 / 2 - 20 * μ * Real.sqrt (2 * (k + 1 : ℝ))) *
            ((latticeBall (k + 1) N).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
      _ ≤ (G0.edgeFinset.card : ℝ) := hG0_edge

/-- Direct modular blowup of `G : SimpleGraph (Fin m)` onto `Fin n`:
    active vertices `< (n / m) * m` are partitioned into `n / m` blocks of size `m`
    with adjacency inherited via residue modulo `m`; the remaining `n % m` vertices are isolated. -/
def modBlowup {m : ℕ} (hm : 0 < m) (n : ℕ) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) where
  Adj u v :=
    u.val < (n / m) * m ∧
    v.val < (n / m) * m ∧
    G.Adj ⟨u.val % m, Nat.mod_lt u.val hm⟩ ⟨v.val % m, Nat.mod_lt v.val hm⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, G.symm.symm _ _ hadj⟩⟩
  loopless := ⟨fun _ ⟨_, _, hadj⟩ => G.loopless.irrefl _ hadj⟩

lemma modBlowup_cliqueFree {m : ℕ} (hm : 0 < m) (n : ℕ) {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) : (modBlowup hm n G).CliqueFree 4 := by
  intro K hK
  let proj : Fin n → Fin m := fun u => ⟨u.val % m, Nat.mod_lt u.val hm⟩
  have hProjInj : Set.InjOn proj (K : Set (Fin n)) := by
    intro u hu v hv heq
    by_contra huv
    have hadj : G.Adj (proj u) (proj v) := (hK.1 hu hv huv).2.2
    rw [heq] at hadj
    exact G.loopless.irrefl (proj v) hadj
  have hImgClique : G.IsClique (K.image proj : Set (Fin m)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hab (congrArg proj h)
    exact (hK.1 hu hv huv).2.2
  have hImgCard : (K.image proj).card = 4 := by
    rw [Finset.card_image_of_injOn hProjInj, hK.2]
  exact hG (K.image proj) ⟨hImgClique, hImgCard⟩

lemma modBlowup_indepNum_le {m : ℕ} (hm : 0 < m) (n : ℕ) (G : SimpleGraph (Fin m)) :
    (modBlowup hm n G).indepNum ≤ (n / m) * G.indepNum + n % m := by
  rcases (modBlowup hm n G).exists_isNIndepSet_indepNum with ⟨I, hI_indep, hI_card⟩
  let q : ℕ := n / m
  let active : Finset (Fin n) := I.filter fun u => u.val < q * m
  let tail : Finset (Fin n) := I.filter fun u => q * m ≤ u.val
  have hSplit : I.card = active.card + tail.card := by
    have hDisj : Disjoint active tail := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      omega
    have hUnion : active ∪ tail = I := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, active, tail]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hlt : u.val < q * m
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, Nat.le_of_not_lt hlt⟩
    rw [← hUnion, Finset.card_union_of_disjoint hDisj]
  have hTailLe : tail.card ≤ n % m := by
    have hqm_mod : q * m + n % m = n := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod n m
    have hCard := Finset.card_le_card_of_injOn (fun u : Fin n => u.val - q * m)
      (s := tail) (t := Finset.range (n % m))
      (fun u hu => by
        have hge : q * m ≤ u.val := (Finset.mem_filter.mp hu).2
        have hlt : u.val < n := u.isLt
        exact Finset.mem_range.mpr (show u.val - q * m < n % m by omega))
      (fun u hu v hv heq => by
        have hu_ge : q * m ≤ u.val := (Finset.mem_filter.mp hu).2
        have hv_ge : q * m ≤ v.val := (Finset.mem_filter.mp hv).2
        change u.val - q * m = v.val - q * m at heq
        exact Fin.ext (by omega))
    simpa [Finset.card_range] using hCard
  have hFiber : active.card =
      ∑ k ∈ Finset.range q, (active.filter fun u => u.val / m = k).card := by
    refine Finset.card_eq_sum_card_fiberwise fun u hu => ?_
    have hlt : u.val < q * m := (Finset.mem_filter.mp hu).2
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hlt)
  have hSliceLe : ∀ k ∈ Finset.range q,
      (active.filter fun u => u.val / m = k).card ≤ G.indepNum := by
    intro k _
    let slice : Finset (Fin n) := active.filter fun u => u.val / m = k
    let proj : Fin n → Fin m := fun u => ⟨u.val % m, Nat.mod_lt u.val hm⟩
    have hSliceInj : Set.InjOn proj (slice : Set (Fin n)) := by
      intro u hu v hv hmod
      have hdu : u.val / m = k := (Finset.mem_filter.mp hu).2
      have hdv : v.val / m = k := (Finset.mem_filter.mp hv).2
      have hmv : u.val % m = v.val % m := congrArg Fin.val hmod
      have eu := Nat.div_add_mod u.val m
      have ev := Nat.div_add_mod v.val m
      exact Fin.ext (by rw [← eu, ← ev, hdu, hdv, hmv])
    have hImgIndep : G.IsIndepSet (slice.image proj : Set (Fin m)) := by
      intro a ha b hb hab hadj
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨u, hu, rfl⟩
      rcases hb with ⟨v, hv, rfl⟩
      have huAct := Finset.mem_filter.mp (Finset.mem_filter.mp hu).1
      have hvAct := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
      have huv : u ≠ v := fun h => hab (congrArg proj h)
      exact hI_indep huAct.1 hvAct.1 huv ⟨huAct.2, hvAct.2, hadj⟩
    calc slice.card = (slice.image proj).card := (Finset.card_image_of_injOn hSliceInj).symm
      _ ≤ G.indepNum := hImgIndep.card_le_indepNum
  have hActiveLe : active.card ≤ q * G.indepNum := by
    rw [hFiber]
    calc ∑ k ∈ Finset.range q, (active.filter fun u => u.val / m = k).card
        ≤ ∑ _k ∈ Finset.range q, G.indepNum := Finset.sum_le_sum hSliceLe
      _ = q * G.indepNum := by simp
  rw [← hI_card, hSplit]
  exact Nat.add_le_add hActiveLe hTailLe

lemma modBlowup_degree_inactive {m : ℕ} (hm : 0 < m) (n : ℕ) (G : SimpleGraph (Fin m))
    {u : Fin n} (hu : (n / m) * m ≤ u.val) : (modBlowup hm n G).degree u = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hlt : u.val < (n / m) * m := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).1
  omega

lemma modBlowup_degree_active {m : ℕ} (hm : 0 < m) (n : ℕ) (G : SimpleGraph (Fin m))
    {u : Fin n} (hu : u.val < (n / m) * m) :
    (modBlowup hm n G).degree u =
      (n / m) * G.degree ⟨u.val % m, Nat.mod_lt u.val hm⟩ := by
  let q : ℕ := n / m
  let a : Fin m := ⟨u.val % m, Nat.mod_lt u.val hm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hBij : ((modBlowup hm n G).neighborFinset u).card =
      ((Finset.range q) ×ˢ G.neighborFinset a).card := by
    refine Finset.card_bij
      (fun v _ => (v.val / m, (⟨v.val % m, Nat.mod_lt v.val hm⟩ : Fin m)))
      (fun v hv => ?_)
      (fun v₁ _ v₂ _ heq => ?_)
      (fun p hp => ?_)
    · have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr hadj.2.1),
         (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.2.2⟩
    · have hdiv : v₁.val / m = v₂.val / m := congrArg Prod.fst heq
      have hmod : v₁.val % m = v₂.val % m := congrArg (fun p => p.2.val) heq
      have e1 := Nat.div_add_mod v₁.val m
      have e2 := Nat.div_add_mod v₂.val m
      exact Fin.ext (by rw [← e1, ← e2, hdiv, hmod])
    · rcases p with ⟨k, b⟩
      obtain ⟨hk, hb⟩ := Finset.mem_product.mp hp
      have hk_lt : k < q := Finset.mem_range.mp hk
      have hval_lt_qm : k * m + b.val < q * m := by
        have hk1 : k + 1 ≤ q := hk_lt
        have hmul : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk1
        have hlt : k * m + b.val < k * m + m := Nat.add_lt_add_left b.isLt (k * m)
        linarith
      have hqm_le_n : q * m ≤ n := Nat.div_mul_le_self n m
      let v : Fin n := ⟨k * m + b.val, lt_of_lt_of_le hval_lt_qm hqm_le_n⟩
      have hv_div : v.val / m = k := by
        show (k * m + b.val) / m = k
        rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
      have hv_mod : v.val % m = b.val := by
        show (k * m + b.val) % m = b.val
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
      have hv_res : (⟨v.val % m, Nat.mod_lt v.val hm⟩ : Fin m) = b := Fin.ext hv_mod
      have hv_mem : v ∈ (modBlowup hm n G).neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨hu, hval_lt_qm, ?_⟩
        rw [hv_res]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp hb
      exact ⟨v, hv_mem, Prod.ext hv_div hv_res⟩
  rw [hBij, Finset.card_product, Finset.card_range]

lemma modBlowup_edgeFinset_card {m : ℕ} (hm : 0 < m) (n : ℕ) (G : SimpleGraph (Fin m)) :
    (modBlowup hm n G).edgeFinset.card = (n / m) ^ 2 * G.edgeFinset.card := by
  let q : ℕ := n / m
  let H : SimpleGraph (Fin n) := modBlowup hm n G
  let active : Finset (Fin n) := Finset.univ.filter fun u => u.val < q * m
  have hDegSumRestrict : ∑ u : Fin n, H.degree u = ∑ u ∈ active, H.degree u := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
    have hge : q * m ≤ u.val := by
      by_contra hlt
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.lt_of_not_ge hlt⟩)
    exact modBlowup_degree_inactive hm n G hge
  have hDegSumEval : ∑ u ∈ active, H.degree u =
      ∑ p ∈ (Finset.range q) ×ˢ (Finset.univ : Finset (Fin m)), q * G.degree p.2 := by
    refine Finset.sum_bij
      (fun u _ => (u.val / m, (⟨u.val % m, Nat.mod_lt u.val hm⟩ : Fin m)))
      (fun u hu => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (Finset.mem_filter.mp hu).2),
         Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ heq => by
        have hdiv : u₁.val / m = u₂.val / m := congrArg Prod.fst heq
        have hmod : u₁.val % m = u₂.val % m := congrArg (fun p => p.2.val) heq
        have e1 := Nat.div_add_mod u₁.val m
        have e2 := Nat.div_add_mod u₂.val m
        exact Fin.ext (by rw [← e1, ← e2, hdiv, hmod]))
      (fun p hp => by
        rcases p with ⟨k, a⟩
        have hk_lt : k < q := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have hval_lt_qm : k * m + a.val < q * m := by
          have hk1 : k + 1 ≤ q := hk_lt
          have hmul : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk1
          have hlt : k * m + a.val < k * m + m := Nat.add_lt_add_left a.isLt (k * m)
          linarith
        have hqm_le_n : q * m ≤ n := Nat.div_mul_le_self n m
        let u : Fin n := ⟨k * m + a.val, lt_of_lt_of_le hval_lt_qm hqm_le_n⟩
        have hu_div : u.val / m = k := by
          show (k * m + a.val) / m = k
          rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.isLt, zero_add]
        have hu_mod : u.val % m = a.val := by
          show (k * m + a.val) % m = a.val
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hval_lt_qm⟩,
          Prod.ext hu_div (Fin.ext hu_mod)⟩)
      (fun u hu => modBlowup_degree_active hm n G (Finset.mem_filter.mp hu).2)
  have hHand : 2 * H.edgeFinset.card = 2 * (q ^ 2 * G.edgeFinset.card) := by
    calc 2 * H.edgeFinset.card
        = ∑ u : Fin n, H.degree u := H.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ p ∈ (Finset.range q) ×ˢ (Finset.univ : Finset (Fin m)), q * G.degree p.2 := by
            rw [hDegSumRestrict, hDegSumEval]
      _ = ∑ _k ∈ Finset.range q, ∑ a : Fin m, q * G.degree a := Finset.sum_product _ _ _
      _ = q * (q * ∑ a : Fin m, G.degree a) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = q * (q * (2 * G.edgeFinset.card)) := by rw [G.sum_degrees_eq_twice_card_edges]
      _ = 2 * (q ^ 2 * G.edgeFinset.card) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) hHand

end OMA.BollobasErdos

open Filter SimpleGraph OMA.BollobasErdos
open scoped Classical

theorem OMA.solution : type_of% @Erdos22.erdos_22.variants.bollobas_erdos_lower := by
  intro ε δ hε hδ
  let gap : ℝ := min (ε / 2) (1 / 16)
  have hgap_pos : 0 < gap := lt_min (half_pos hε) (by norm_num)
  have hgap_le_half : gap ≤ ε / 2 := min_le_left _ _
  have hgap_le_sixteenth : gap ≤ 1 / 16 := min_le_right _ _
  obtain ⟨m, G, hm_pos, hG_cl, hG_ind, hG_edge⟩ :=
    exists_lattice_seed (gap := gap) (alpha := δ / 2) hgap_pos (half_pos hδ)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (m : ℝ) (max (2 * (m : ℝ) / δ) (2 * (m : ℝ) / ε)))
  filter_upwards [eventually_ge_atTop N0] with n hn
  have hn_ge_N0 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_le_n : (m : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans (hN0.trans hn_ge_N0)
  have hδ_thresh : 2 * (m : ℝ) ≤ δ * (n : ℝ) := by
    have h := (div_le_iff₀ hδ).mp (((le_max_left _ _).trans (le_max_right _ _)).trans (hN0.trans hn_ge_N0))
    linarith
  have hε_thresh : 2 * (m : ℝ) ≤ ε * (n : ℝ) := by
    have h := (div_le_iff₀ hε).mp (((le_max_right _ _).trans (le_max_right _ _)).trans (hN0.trans hn_ge_N0))
    linarith
  refine ⟨modBlowup hm_pos n G, modBlowup_cliqueFree hm_pos n hG_cl, ?_, ?_⟩
  · -- Independence number ≤ δ * n
    have hNatInd : ((modBlowup hm_pos n G).indepNum : ℝ) ≤
        ((n / m : ℕ) : ℝ) * (G.indepNum : ℝ) + ((n % m : ℕ) : ℝ) := by
      exact_mod_cast modBlowup_indepNum_le hm_pos n G
    have hModLe : ((n % m : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.mod_lt n hm_pos).le
    have hQmLe : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self n m
    have hMainTerm : ((n / m : ℕ) : ℝ) * (G.indepNum : ℝ) ≤ (δ / 2) * (n : ℝ) := by
      calc ((n / m : ℕ) : ℝ) * (G.indepNum : ℝ)
          ≤ ((n / m : ℕ) : ℝ) * (δ / 2 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hG_ind (Nat.cast_nonneg _)
        _ = (δ / 2) * (((n / m : ℕ) : ℝ) * (m : ℝ)) := by ring
        _ ≤ (δ / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hQmLe (by positivity)
    linarith
  · -- Edge count ≥ (1 / 8 - ε) * n ^ 2
    let density : ℝ := 1 / 8 - gap
    have hdens_nn : 0 ≤ density := by dsimp [density]; linarith
    have hdens_le : density ≤ 1 / 8 := by dsimp [density]; linarith
    have hEdgeEq : ((modBlowup hm_pos n G).edgeFinset.card : ℝ) =
        ((n / m : ℕ) : ℝ) ^ 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast modBlowup_edgeFinset_card hm_pos n G
    have hQmGe : (n : ℝ) - (m : ℝ) ≤ ((n / m : ℕ) : ℝ) * (m : ℝ) := by
      have hDivMod : ((n / m : ℕ) : ℝ) * (m : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
        have hEq : (n / m) * m + n % m = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
        exact_mod_cast hEq
      have hModLe : ((n % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt n hm_pos).le
      linarith
    have hSqGe : ((n : ℝ) - (m : ℝ)) ^ 2 ≤ (((n / m : ℕ) : ℝ) * (m : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hQmGe 2
    have hLossBound : density * (2 * (m : ℝ) * (n : ℝ)) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have h2mn : 2 * (m : ℝ) * (n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
        calc 2 * (m : ℝ) * (n : ℝ) ≤ (ε * (n : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hε_thresh (Nat.cast_nonneg n)
          _ = ε * (n : ℝ) ^ 2 := by ring
      calc density * (2 * (m : ℝ) * (n : ℝ))
          ≤ (1 / 8 : ℝ) * (2 * (m : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hdens_le (by positivity)
        _ ≤ (1 / 8 : ℝ) * (ε * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h2mn (by norm_num)
        _ ≤ (ε / 2) * (n : ℝ) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    have hGapDiff : (ε / 2) * (n : ℝ) ^ 2 ≤ (ε - gap) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc (1 / 8 - ε) * (n : ℝ) ^ 2
        = density * (n : ℝ) ^ 2 - (ε - gap) * (n : ℝ) ^ 2 := by dsimp [density]; ring
      _ ≤ density * (n : ℝ) ^ 2 - density * (2 * (m : ℝ) * (n : ℝ)) := by linarith
      _ = density * ((n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ)) := by ring
      _ ≤ density * ((n : ℝ) - (m : ℝ)) ^ 2 := by
            have hpoly : (n : ℝ) ^ 2 - 2 * (m : ℝ) * (n : ℝ) ≤ ((n : ℝ) - (m : ℝ)) ^ 2 := by
              nlinarith [sq_nonneg (m : ℝ)]
            exact mul_le_mul_of_nonneg_left hpoly hdens_nn
      _ ≤ density * (((n / m : ℕ) : ℝ) * (m : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hSqGe hdens_nn
      _ = ((n / m : ℕ) : ℝ) ^ 2 * (density * (m : ℝ) ^ 2) := by ring
      _ ≤ ((n / m : ℕ) : ℝ) ^ 2 * (G.edgeFinset.card : ℝ) :=
            mul_le_mul_of_nonneg_left hG_edge (sq_nonneg _)
      _ = ((modBlowup hm_pos n G).edgeFinset.card : ℝ) := hEdgeEq.symm

