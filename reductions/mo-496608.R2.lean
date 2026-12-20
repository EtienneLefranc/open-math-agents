import OMAStatements.S_mo_496608
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

-- Reduction mo-496608.R2 of MathOverflow 496608 (unit coordinate-product differences).
-- Credit: @EtienneLefranc

/-!
# Reduction 2 of `mo-496608`: affine normalization, sharp `n = 1, 2` bounds, and reduction to `ℂ`

MathOverflow 496608 asks for a linear upper bound `|S| ≤ C * n` on finite sets `S ⊆ K^n` whose
pairwise coordinate-difference products all equal `±1`, over any field `K` of characteristic `0`
or sufficiently large characteristic `p₀(n) < ringChar K`.

We prove unconditionally in `main`:
1. Coordinate distinctness: distinct elements of a `UnitDifferences` set disagree in every
   coordinate.
2. Full affine and diagonal-scaling normalization: every `UnitDifferences` set `S ⊆ K^n` with
   `2 ≤ S.card` maps bijectively to a `UnitDifferences` set `T ⊆ K^n` of identical cardinality
   containing both the all-zeros vector `0` and the all-ones vector `1`.
3. Sharp dimension-one bound (`n = 1`): `S.card ≤ 2` whenever `ringChar K = 0 ∨ 5 < ringChar K`.
4. Sharp dimension-two bound (`n = 2`): `S.card ≤ 4` whenever `ringChar K = 0 ∨ 5 < ringChar K`
   (matching the optimal `{0, 1, φ, φ + 1}` clique), via the four quadratic residue classes
   `x² - x + 1`, `x² - 3x + 1`, `x² + x - 1`, `x² - x - 1` and explicit polynomial exclusions.

This cleanly decouples the remaining `n ≥ 3` problem into two independent hypotheses:
- `H1`: the normalized linear clique bound strictly over `ℂ` (`0, 1 ∈ S`, `n ≥ 3`), directly
  exposing the complex-analytic / Hermitian-balancing core;
- `H2`: the Lefschetz / Nullstellensatz transfer principle from `ℂ` to arbitrary fields `K` of
  characteristic `0` or sufficiently large prime characteristic `p₀ < ringChar K`.
-/

namespace OMA.R_mo_496608_R2

open Finset
open scoped BigOperators Classical

/-- Normalized linear clique bound over `ℂ` for dimensions `n ≥ 3`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ n : ℕ, 3 ≤ n →
      ∀ S : Finset (Fin n → ℂ),
        (fun _ : Fin n => (0 : ℂ)) ∈ S →
        (fun _ : Fin n => (1 : ℂ)) ∈ S →
        OMA.S_mo_496608.UnitDifferences S → S.card ≤ C * n

/-- Lefschetz / Nullstellensatz transfer from `ℂ` to arbitrary fields of characteristic `0` or
sufficiently large prime characteristic. -/
def H2 : Prop :=
  ∀ n m : ℕ, 3 ≤ n → 2 ≤ m →
    (∀ S : Finset (Fin n → ℂ),
      (fun _ : Fin n => (0 : ℂ)) ∈ S →
      (fun _ : Fin n => (1 : ℂ)) ∈ S →
      OMA.S_mo_496608.UnitDifferences S → S.card ≤ m) →
    ∃ p₀ : ℕ, ∀ (K : Type) [Field K], ringChar K = 0 ∨ p₀ < ringChar K →
      ∀ S : Finset (Fin n → K),
        (fun _ : Fin n => (0 : K)) ∈ S →
        (fun _ : Fin n => (1 : K)) ∈ S →
        OMA.S_mo_496608.UnitDifferences S → S.card ≤ m

section

private lemma nat_cast_ne_zero_of_ringChar {K : Type} [Field K] {p₀ m : ℕ}
    (hchar : ringChar K = 0 ∨ p₀ < ringChar K) (hm0 : 0 < m) (hmp : m ≤ p₀) :
    (m : K) ≠ 0 := by
  intro hm
  have hdvd : ringChar K ∣ m := (CharP.cast_eq_zero_iff K (ringChar K) m).mp hm
  rcases hchar with h0 | hgt
  · rw [h0] at hdvd
    exact absurd (zero_dvd_iff.mp hdvd) (Nat.ne_of_gt hm0)
  · have hle : ringChar K ≤ m := Nat.le_of_dvd hm0 hdvd
    omega

private lemma coord_ne_of_unitDiff {K : Type} [Field K] {n : ℕ} {S : Finset (Fin n → K)}
    (hS : OMA.S_mo_496608.UnitDifferences S) {x y : Fin n → K}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (i : Fin n) :
    x i ≠ y i := by
  intro heq
  have hprod : (∏ j : Fin n, (x j - y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr heq)
  rcases hS x hx y hy hne with h1 | h1
  · exact one_ne_zero (h1.symm.trans hprod)
  · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hprod)

private lemma unitDiff_translate {K : Type} [Field K] {n : ℕ} {S : Finset (Fin n → K)}
    (hS : OMA.S_mo_496608.UnitDifferences S) (t : Fin n → K) :
    OMA.S_mo_496608.UnitDifferences (S.image (fun x i => x i - t i)) ∧
      (S.image (fun x i => x i - t i)).card = S.card := by
  have hinj : Function.Injective (fun (x : Fin n → K) (i : Fin n) => x i - t i) := by
    intro x y hxy
    funext i
    exact sub_left_inj.mp (congrFun hxy i)
  refine ⟨?_, Finset.card_image_of_injective S hinj⟩
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  have hsub : (∏ i : Fin n, (x i - t i - (y i - t i))) = ∏ i : Fin n, (x i - y i) := by
    refine Finset.prod_congr rfl ?_
    intro i _
    ring
  rw [hsub]
  exact hS x hx y hy hxy

private lemma unitDiff_scale {K : Type} [Field K] {n : ℕ} {S : Finset (Fin n → K)}
    (hS : OMA.S_mo_496608.UnitDifferences S) (a : Fin n → K)
    (ha : (∏ i : Fin n, a i) = 1 ∨ (∏ i : Fin n, a i) = -1) :
    OMA.S_mo_496608.UnitDifferences (S.image (fun x i => a i * x i)) ∧
      (S.image (fun x i => a i * x i)).card = S.card := by
  have hane : ∀ i : Fin n, a i ≠ 0 := by
    intro i hi
    have hprod : (∏ j : Fin n, a j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rcases ha with h1 | h1
    · exact one_ne_zero (h1.symm.trans hprod)
    · exact neg_ne_zero.mpr one_ne_zero (h1.symm.trans hprod)
  have hinj : Function.Injective (fun (x : Fin n → K) (i : Fin n) => a i * x i) := by
    intro x y hxy
    funext i
    exact mul_left_cancel₀ (hane i) (congrFun hxy i)
  refine ⟨?_, Finset.card_image_of_injective S hinj⟩
  intro u hu v hv huv
  rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  have hmul :
      (∏ i : Fin n, (a i * x i - a i * y i)) =
        (∏ i : Fin n, a i) * ∏ i : Fin n, (x i - y i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro i _
    ring
  rw [hmul]
  rcases ha with ha1 | ha1 <;> rcases hS x hx y hy hxy with hs1 | hs1 <;>
    simp [ha1, hs1]

private lemma exists_normalized {K : Type} [Field K] {n : ℕ} {S : Finset (Fin n → K)}
    (hS : OMA.S_mo_496608.UnitDifferences S) (hcard : 2 ≤ S.card) :
    ∃ T : Finset (Fin n → K),
      T.card = S.card ∧
      (fun _ : Fin n => (0 : K)) ∈ T ∧
      (fun _ : Fin n => (1 : K)) ∈ T ∧
      OMA.S_mo_496608.UnitDifferences T := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨hS₁, hcard₁⟩ := unitDiff_translate hS x₀
  let S₁ : Finset (Fin n → K) := S.image (fun x i => x i - x₀ i)
  have h0S₁ : (fun _ : Fin n => (0 : K)) ∈ S₁ :=
    Finset.mem_image.mpr ⟨x₀, hx₀, by funext i; exact sub_self (x₀ i)⟩
  let u : Fin n → K := fun i => x₁ i - x₀ i
  have huS₁ : u ∈ S₁ := Finset.mem_image.mpr ⟨x₁, hx₁, rfl⟩
  have hune : u ≠ (fun _ : Fin n => (0 : K)) := by
    intro h
    apply hne
    funext i
    have hi : x₁ i - x₀ i = 0 := congrFun h i
    exact (sub_eq_zero.mp hi).symm
  have huprod : (∏ i : Fin n, u i) = 1 ∨ (∏ i : Fin n, u i) = -1 := by
    have h := hS₁ u huS₁ (fun _ : Fin n => (0 : K)) h0S₁ hune
    simpa [u] using h
  let a : Fin n → K := fun i => (u i)⁻¹
  have haprod : (∏ i : Fin n, a i) = 1 ∨ (∏ i : Fin n, a i) = -1 := by
    have hinv : (∏ i : Fin n, a i) = (∏ i : Fin n, u i)⁻¹ := by
      simp [a, Finset.prod_inv_distrib]
    rw [hinv]
    rcases huprod with h1 | h1 <;> simp [h1]
  obtain ⟨hT, hcardT⟩ := unitDiff_scale hS₁ a haprod
  refine ⟨S₁.image (fun x i => a i * x i), hcardT.trans hcard₁, ?_, ?_, hT⟩
  · exact Finset.mem_image.mpr ⟨fun _ => 0, h0S₁, by funext i; simp⟩
  · refine Finset.mem_image.mpr ⟨u, huS₁, ?_⟩
    funext i
    have hui : u i ≠ 0 := by
      have hcoord := coord_ne_of_unitDiff hS₁ huS₁ h0S₁ hune i
      exact hcoord
    exact inv_mul_cancel₀ hui

private lemma card_le_two_of_dim_one {K : Type} [Field K]
    (hchar : ringChar K = 0 ∨ 5 < ringChar K)
    {S : Finset (Fin 1 → K)} (hS : OMA.S_mo_496608.UnitDifferences S) :
    S.card ≤ 2 := by
  by_contra hgt
  have h2 : 2 ≤ S.card := by omega
  obtain ⟨T, hcardT, h0, h1, hT⟩ := exists_normalized hS h2
  have hne01 : (fun _ : Fin 1 => (0 : K)) ≠ (fun _ : Fin 1 => (1 : K)) := by
    intro h
    exact zero_ne_one (congrFun h 0)
  have hsub : ({(fun _ : Fin 1 => (0 : K)), (fun _ : Fin 1 => (1 : K))} : Finset (Fin 1 → K)) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hpair :
      ({(fun _ : Fin 1 => (0 : K)), (fun _ : Fin 1 => (1 : K))} : Finset (Fin 1 → K)).card = 2 :=
    Finset.card_pair hne01
  have hsdiff :
      (T \ {(fun _ : Fin 1 => (0 : K)), (fun _ : Fin 1 => (1 : K))}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle : T.card ≤ 2 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [hemp, Finset.card_empty, zero_add, hpair] at h
      omega
    omega
  obtain ⟨z, hz⟩ := hsdiff
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
  obtain ⟨hzT, hzne⟩ := hz
  push Not at hzne
  have hz0 : z 0 = 1 ∨ z 0 = -1 := by
    have h := hT z hzT (fun _ => 0) h0 hzne.1
    simpa [Fin.prod_univ_one] using h
  have hz1 : z 0 - 1 = 1 ∨ z 0 - 1 = -1 := by
    have h := hT z hzT (fun _ => 1) h1 hzne.2
    simpa [Fin.prod_univ_one] using h
  have h2ne : (2 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 2) (by omega : 2 ≤ 5)
  have h3ne : (3 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 3) (by omega : 3 ≤ 5)
  rcases hz0 with ha | ha <;> rcases hz1 with hb | hb
  · exact one_ne_zero (by linear_combination ha - hb : (1 : K) = 0)
  · exact one_ne_zero (by linear_combination hb - ha : (1 : K) = 0)
  · exact h3ne (by linear_combination ha - hb : (3 : K) = 0)
  · exact one_ne_zero (by linear_combination ha - hb : (1 : K) = 0)

private lemma dim_two_same_class_eq {K : Type} [Field K]
    {T : Finset (Fin 2 → K)} (hT : OMA.S_mo_496608.UnitDifferences T)
    {s q : K} (hdisc1 : -(s ^ 2 - 4 * q) ≠ 1) (hdisc2 : -(s ^ 2 - 4 * q) ≠ -1)
    {p₁ p₂ : Fin 2 → K} (hp₁ : p₁ ∈ T) (hp₂ : p₂ ∈ T)
    (hs₁ : p₁ 0 + p₁ 1 = s) (hq₁ : p₁ 0 * p₁ 1 = q)
    (hs₂ : p₂ 0 + p₂ 1 = s) (hq₂ : p₂ 0 * p₂ 1 = q) :
    p₁ = p₂ := by
  by_contra hne
  have hxne : p₁ 0 ≠ p₂ 0 := coord_ne_of_unitDiff hT hp₁ hp₂ hne 0
  have hf₁ : p₁ 0 ^ 2 - s * p₁ 0 + q = 0 := by
    linear_combination p₁ 0 * hs₁ - hq₁
  have hf₂ : p₂ 0 ^ 2 - s * p₂ 0 + q = 0 := by
    linear_combination p₂ 0 * hs₂ - hq₂
  have hfac : (p₁ 0 - p₂ 0) * (p₁ 0 + p₂ 0 - s) = 0 := by
    linear_combination hf₁ - hf₂
  have hsum : p₁ 0 + p₂ 0 = s := by
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hxne
    · exact sub_eq_zero.mp h0
  have hy₁ : p₁ 1 = p₂ 0 := by linear_combination hs₁ - hsum
  have hy₂ : p₂ 1 = p₁ 0 := by linear_combination hs₂ - hsum
  have hprod : (p₁ 0 - p₂ 0) * (p₁ 1 - p₂ 1) = -(s ^ 2 - 4 * q) := by
    rw [hy₁, hy₂]
    have hmul : p₁ 0 * p₂ 0 = q := by rw [← hy₁]; exact hq₁
    linear_combination -(p₁ 0 + p₂ 0 + s) * hsum + 4 * hmul
  have hdiff := hT p₁ hp₁ p₂ hp₂ hne
  rw [Fin.prod_univ_two, hprod] at hdiff
  rcases hdiff with h1 | h1
  · exact hdisc1 h1
  · exact hdisc2 h1

private lemma dim_two_quad_eqs {K : Type} [Field K] {x y ε₁ ε₂ : K}
    (h1 : x * y = ε₁) (h2 : (x - 1) * (y - 1) = ε₂) :
    x + y = ε₁ - ε₂ + 1 ∧ y = (ε₁ - ε₂ + 1) - x ∧
      x ^ 2 - (ε₁ - ε₂ + 1) * x + ε₁ = 0 := by
  have hs : x + y = ε₁ - ε₂ + 1 := by linear_combination h1 - h2
  have hy : y = (ε₁ - ε₂ + 1) - x := by linear_combination hs
  have hf : x ^ 2 - (ε₁ - ε₂ + 1) * x + ε₁ = 0 := by linear_combination x * hs - h1
  exact ⟨hs, hy, hf⟩

private lemma card_le_four_of_dim_two {K : Type} [Field K]
    (hchar : ringChar K = 0 ∨ 5 < ringChar K)
    {S : Finset (Fin 2 → K)} (hS : OMA.S_mo_496608.UnitDifferences S) :
    S.card ≤ 4 := by
  by_cases hlt : S.card ≤ 1
  · omega
  have h2 : 2 ≤ S.card := by omega
  obtain ⟨T, hcardT, h0, h1, hT⟩ := exists_normalized hS h2
  have h2ne : (2 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 2) (by omega : 2 ≤ 5)
  have h3ne : (3 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 3) (by omega : 3 ≤ 5)
  have h4ne : (4 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 4) (by omega : 4 ≤ 5)
  have h5ne : (5 : K) ≠ 0 := by
    simpa using nat_cast_ne_zero_of_ringChar hchar (by omega : 0 < 5) (by omega : 5 ≤ 5)
  have h6ne : (6 : K) ≠ 0 := by
    have hmul : (2 : K) * 3 ≠ 0 := mul_ne_zero h2ne h3ne
    convert hmul using 1
    norm_num
  let z0 : Fin 2 → K := fun _ => 0
  let z1 : Fin 2 → K := fun _ => 1
  let U : Finset (Fin 2 → K) := T \ {z0, z1}
  let UA : Finset (Fin 2 → K) := U.filter (fun p => p 0 * p 1 = 1 ∧ (p 0 - 1) * (p 1 - 1) = 1)
  let UB : Finset (Fin 2 → K) := U.filter (fun p => p 0 * p 1 = 1 ∧ (p 0 - 1) * (p 1 - 1) = -1)
  let UC : Finset (Fin 2 → K) := U.filter (fun p => p 0 * p 1 = -1 ∧ (p 0 - 1) * (p 1 - 1) = 1)
  let UD : Finset (Fin 2 → K) := U.filter (fun p => p 0 * p 1 = -1 ∧ (p 0 - 1) * (p 1 - 1) = -1)
  have hUmem : ∀ p ∈ U, p ∈ T ∧ p ≠ z0 ∧ p ≠ z1 := by
    intro p hp
    simp only [U, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hp
    push Not at hp
    exact ⟨hp.1, hp.2.1, hp.2.2⟩
  have hUcov : U ⊆ UA ∪ UB ∪ UC ∪ UD := by
    intro p hp
    obtain ⟨hpT, hp0, hp1⟩ := hUmem p hp
    have he1 : p 0 * p 1 = 1 ∨ p 0 * p 1 = -1 := by
      have h := hT p hpT z0 h0 hp0
      simpa [z0, Fin.prod_univ_two] using h
    have he2 : (p 0 - 1) * (p 1 - 1) = 1 ∨ (p 0 - 1) * (p 1 - 1) = -1 := by
      have h := hT p hpT z1 h1 hp1
      simpa [z1, Fin.prod_univ_two] using h
    simp only [UA, UB, UC, UD, Finset.mem_union, Finset.mem_filter]
    rcases he1 with h1' | h1' <;> rcases he2 with h2' | h2'
    · left; left; left; exact ⟨hp, h1', h2'⟩
    · left; left; right; exact ⟨hp, h1', h2'⟩
    · left; right; exact ⟨hp, h1', h2'⟩
    · right; exact ⟨hp, h1', h2'⟩
  have hAcard : UA.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p₁ hp₁ p₂ hp₂
    simp only [UA, Finset.mem_filter] at hp₁ hp₂
    have hq₁ := dim_two_quad_eqs hp₁.2.1 hp₁.2.2
    have hq₂ := dim_two_quad_eqs hp₂.2.1 hp₂.2.2
    refine dim_two_same_class_eq (s := 1) (q := 1) hT ?_ ?_ (hUmem p₁ hp₁.1).1 (hUmem p₂ hp₂.1).1
      (by linear_combination hq₁.1) hp₁.2.1 (by linear_combination hq₂.1) hp₂.2.1
    · intro h; exact h2ne (by linear_combination h : (2 : K) = 0)
    · intro h; exact h4ne (by linear_combination h : (4 : K) = 0)
  have hBcard : UB.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p₁ hp₁ p₂ hp₂
    simp only [UB, Finset.mem_filter] at hp₁ hp₂
    have hq₁ := dim_two_quad_eqs hp₁.2.1 hp₁.2.2
    have hq₂ := dim_two_quad_eqs hp₂.2.1 hp₂.2.2
    refine dim_two_same_class_eq (s := 3) (q := 1) hT ?_ ?_ (hUmem p₁ hp₁.1).1 (hUmem p₂ hp₂.1).1
      (by linear_combination hq₁.1) hp₁.2.1 (by linear_combination hq₂.1) hp₂.2.1
    · intro h; exact h6ne (by linear_combination -h : (6 : K) = 0)
    · intro h; exact h4ne (by linear_combination -h : (4 : K) = 0)
  have hCcard : UC.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p₁ hp₁ p₂ hp₂
    simp only [UC, Finset.mem_filter] at hp₁ hp₂
    have hq₁ := dim_two_quad_eqs hp₁.2.1 hp₁.2.2
    have hq₂ := dim_two_quad_eqs hp₂.2.1 hp₂.2.2
    refine dim_two_same_class_eq (s := -1) (q := -1) hT ?_ ?_ (hUmem p₁ hp₁.1).1 (hUmem p₂ hp₂.1).1
      (by linear_combination hq₁.1) hp₁.2.1 (by linear_combination hq₂.1) hp₂.2.1
    · intro h; exact h6ne (by linear_combination -h : (6 : K) = 0)
    · intro h; exact h4ne (by linear_combination -h : (4 : K) = 0)
  have hDcard : UD.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro p₁ hp₁ p₂ hp₂
    simp only [UD, Finset.mem_filter] at hp₁ hp₂
    have hq₁ := dim_two_quad_eqs hp₁.2.1 hp₁.2.2
    have hq₂ := dim_two_quad_eqs hp₂.2.1 hp₂.2.2
    refine dim_two_same_class_eq (s := 1) (q := -1) hT ?_ ?_ (hUmem p₁ hp₁.1).1 (hUmem p₂ hp₂.1).1
      (by linear_combination hq₁.1) hp₁.2.1 (by linear_combination hq₂.1) hp₂.2.1
    · intro h; exact h6ne (by linear_combination -h : (6 : K) = 0)
    · intro h; exact h4ne (by linear_combination -h : (4 : K) = 0)
  have hAB : ∀ pA ∈ UA, ∀ pB ∈ UB, False := by
    intro pA hpA pB hpB
    simp only [UA, UB, Finset.mem_filter] at hpA hpB
    have hne : pA ≠ pB := by
      intro h; subst h
      exact h2ne (by linear_combination hpB.2.2 - hpA.2.2 : (2 : K) = 0)
    have qA := dim_two_quad_eqs hpA.2.1 hpA.2.2
    have qB := dim_two_quad_eqs hpB.2.1 hpB.2.2
    have fA : pA 0 ^ 2 - pA 0 + 1 = 0 := by linear_combination qA.2.2
    have fB : pB 0 ^ 2 - 3 * pB 0 + 1 = 0 := by linear_combination qB.2.2
    have yA : pA 1 = 1 - pA 0 := by linear_combination qA.2.1
    have yB : pB 1 = 3 - pB 0 := by linear_combination qB.2.1
    have hP : (pA 0 - pB 0) * (pA 1 - pB 1) = 1 ∨ (pA 0 - pB 0) * (pA 1 - pB 1) = -1 := by
      have h := hT pA (hUmem pA hpA.1).1 pB (hUmem pB hpB.1).1 hne
      simpa [Fin.prod_univ_two] using h
    rw [yA, yB] at hP
    rcases hP with hP1 | hP1
    · exact h4ne (by
        linear_combination (-2 * pA 0 * pB 0 + 3 * pA 0 + pB 0 - 2) * hP1
          - (2 * pA 0 * pB 0 - 3 * pA 0 - 4 * pB 0 ^ 2 + 11 * pB 0 - 7) * fA
          - (2 * pA 0 * pB 0 - 3 * pA 0 - pB 0 + 5) * fB : (4 : K) = 0)
    · exact h6ne (by
        linear_combination (-2 * pA 0 * pB 0 + 3 * pA 0 + pB 0) * hP1
          - (2 * pA 0 * pB 0 - 3 * pA 0 - 4 * pB 0 ^ 2 + 11 * pB 0 - 9) * fA
          - (2 * pA 0 * pB 0 - 3 * pA 0 - pB 0 + 3) * fB : (6 : K) = 0)
  have hAC : ∀ pA ∈ UA, ∀ pC ∈ UC, False := by
    intro pA hpA pC hpC
    simp only [UA, UC, Finset.mem_filter] at hpA hpC
    have hne : pA ≠ pC := by
      intro h; subst h
      exact h2ne (by linear_combination hpC.2.1 - hpA.2.1 : (2 : K) = 0)
    have qA := dim_two_quad_eqs hpA.2.1 hpA.2.2
    have qC := dim_two_quad_eqs hpC.2.1 hpC.2.2
    have fA : pA 0 ^ 2 - pA 0 + 1 = 0 := by linear_combination qA.2.2
    have fC : pC 0 ^ 2 + pC 0 - 1 = 0 := by linear_combination qC.2.2
    have yA : pA 1 = 1 - pA 0 := by linear_combination qA.2.1
    have yC : pC 1 = -1 - pC 0 := by linear_combination qC.2.1
    have hP : (pA 0 - pC 0) * (pA 1 - pC 1) = 1 ∨ (pA 0 - pC 0) * (pA 1 - pC 1) = -1 := by
      have h := hT pA (hUmem pA hpA.1).1 pC (hUmem pC hpC.1).1 hne
      simpa [Fin.prod_univ_two] using h
    rw [yA, yC] at hP
    rcases hP with hP1 | hP1
    · exact h4ne (by
        linear_combination (-2 * pA 0 * pC 0 - pA 0 + pC 0) * hP1
          - (2 * pA 0 * pC 0 + pA 0 - 4 * pC 0 ^ 2 - 5 * pC 0 - 1) * fA
          - (2 * pA 0 * pC 0 + pA 0 - pC 0 + 3) * fC : (4 : K) = 0)
    · exact h6ne (by
        linear_combination (-2 * pA 0 * pC 0 - pA 0 + pC 0 + 2) * hP1
          - (2 * pA 0 * pC 0 + pA 0 - 4 * pC 0 ^ 2 - 5 * pC 0 - 3) * fA
          - (2 * pA 0 * pC 0 + pA 0 - pC 0 + 1) * fC : (6 : K) = 0)
  have hAD : ∀ pA ∈ UA, ∀ pD ∈ UD, False := by
    intro pA hpA pD hpD
    simp only [UA, UD, Finset.mem_filter] at hpA hpD
    have hne : pA ≠ pD := by
      intro h; subst h
      exact h2ne (by linear_combination hpD.2.1 - hpA.2.1 : (2 : K) = 0)
    have qA := dim_two_quad_eqs hpA.2.1 hpA.2.2
    have qD := dim_two_quad_eqs hpD.2.1 hpD.2.2
    have fA : pA 0 ^ 2 - pA 0 + 1 = 0 := by linear_combination qA.2.2
    have fD : pD 0 ^ 2 - pD 0 - 1 = 0 := by linear_combination qD.2.2
    have yA : pA 1 = 1 - pA 0 := by linear_combination qA.2.1
    have yD : pD 1 = 1 - pD 0 := by linear_combination qD.2.1
    have hP : (pA 0 - pD 0) * (pA 1 - pD 1) = 1 ∨ (pA 0 - pD 0) * (pA 1 - pD 1) = -1 := by
      have h := hT pA (hUmem pA hpA.1).1 pD (hUmem pD hpD.1).1 hne
      simpa [Fin.prod_univ_two] using h
    rw [yA, yD] at hP
    rcases hP with hP1 | hP1
    · exact h6ne (by
        linear_combination (-2 * pA 0 * pD 0 + pA 0 + pD 0 - 2) * hP1
          - (2 * pA 0 * pD 0 - pA 0 - 4 * pD 0 ^ 2 + 3 * pD 0 + 1) * fA
          - (2 * pA 0 * pD 0 - pA 0 - pD 0 + 5) * fD : (6 : K) = 0)
    · exact h4ne (by
        linear_combination (-2 * pA 0 * pD 0 + pA 0 + pD 0) * hP1
          - (2 * pA 0 * pD 0 - pA 0 - 4 * pD 0 ^ 2 + 3 * pD 0 - 1) * fA
          - (2 * pA 0 * pD 0 - pA 0 - pD 0 + 3) * fD : (4 : K) = 0)
  have hBCD : ∀ pB ∈ UB, ∀ pC ∈ UC, ∀ pD ∈ UD, False := by
    intro pB hpB pC hpC pD hpD
    simp only [UB, UC, UD, Finset.mem_filter] at hpB hpC hpD
    have hneBD : pB ≠ pD := by
      intro h; subst h
      exact h2ne (by linear_combination hpD.2.1 - hpB.2.1 : (2 : K) = 0)
    have hneCD : pC ≠ pD := by
      intro h; subst h
      exact h2ne (by linear_combination hpD.2.2 - hpC.2.2 : (2 : K) = 0)
    have hneBC : pB ≠ pC := by
      intro h; subst h
      exact h2ne (by linear_combination hpC.2.1 - hpB.2.1 : (2 : K) = 0)
    have qB := dim_two_quad_eqs hpB.2.1 hpB.2.2
    have qC := dim_two_quad_eqs hpC.2.1 hpC.2.2
    have qD := dim_two_quad_eqs hpD.2.1 hpD.2.2
    have fB : pB 0 ^ 2 - 3 * pB 0 + 1 = 0 := by linear_combination qB.2.2
    have fC : pC 0 ^ 2 + pC 0 - 1 = 0 := by linear_combination qC.2.2
    have fD : pD 0 ^ 2 - pD 0 - 1 = 0 := by linear_combination qD.2.2
    have yB : pB 1 = 3 - pB 0 := by linear_combination qB.2.1
    have yC : pC 1 = -1 - pC 0 := by linear_combination qC.2.1
    have yD : pD 1 = 1 - pD 0 := by linear_combination qD.2.1
    have hPBD : (pB 0 - pD 0) * (pB 1 - pD 1) = 1 ∨ (pB 0 - pD 0) * (pB 1 - pD 1) = -1 := by
      have h := hT pB (hUmem pB hpB.1).1 pD (hUmem pD hpD.1).1 hneBD
      simpa [Fin.prod_univ_two] using h
    have hPCD : (pC 0 - pD 0) * (pC 1 - pD 1) = 1 ∨ (pC 0 - pD 0) * (pC 1 - pD 1) = -1 := by
      have h := hT pC (hUmem pC hpC.1).1 pD (hUmem pD hpD.1).1 hneCD
      simpa [Fin.prod_univ_two] using h
    have hPBC : (pB 0 - pC 0) * (pB 1 - pC 1) = 1 ∨ (pB 0 - pC 0) * (pB 1 - pC 1) = -1 := by
      have h := hT pB (hUmem pB hpB.1).1 pC (hUmem pC hpC.1).1 hneBC
      simpa [Fin.prod_univ_two] using h
    rw [yB, yD] at hPBD
    rw [yC, yD] at hPCD
    rw [yB, yC] at hPBC
    have hBD_eq : pB 0 = pD 0 + 1 := by
      have hfac : (pB 0 - pD 0 - 1) * (pB 0 + pD 0 - 2) = 0 := by
        linear_combination fB - fD
      rcases mul_eq_zero.mp hfac with h0' | h0'
      · linear_combination h0'
      · exfalso
        have hsub : pB 0 = 2 - pD 0 := by linear_combination h0'
        rw [hsub] at hPBD
        rcases hPBD with hP1 | hP1
        · exact h5ne (by linear_combination -hP1 - 4 * fD : (5 : K) = 0)
        · exact h3ne (by linear_combination -hP1 - 4 * fD : (3 : K) = 0)
    have hCD_eq : pC 0 = pD 0 - 1 := by
      have hfac : (pC 0 - pD 0 + 1) * (pC 0 + pD 0) = 0 := by
        linear_combination fC - fD
      rcases mul_eq_zero.mp hfac with h0' | h0'
      · linear_combination h0'
      · exfalso
        have hsub : pC 0 = -pD 0 := by linear_combination h0'
        rw [hsub] at hPCD
        rcases hPCD with hP1 | hP1
        · exact h5ne (by linear_combination -hP1 - 4 * fD : (5 : K) = 0)
        · exact h3ne (by linear_combination -hP1 - 4 * fD : (3 : K) = 0)
    rw [hBD_eq, hCD_eq] at hPBC
    rcases hPBC with hP1 | hP1
    · exact h3ne (by linear_combination hP1 : (3 : K) = 0)
    · exact h5ne (by linear_combination hP1 : (5 : K) = 0)
  have hUcard : U.card ≤ 2 := by
    by_cases hA : UA.Nonempty
    · obtain ⟨pA, hpA⟩ := hA
      have hB0 : UB = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun pB hpB => hAB pA hpA pB hpB)
      have hC0 : UC = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun pC hpC => hAC pA hpA pC hpC)
      have hD0 : UD = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun pD hpD => hAD pA hpA pD hpD)
      have hsub : U ⊆ UA := by simpa [hB0, hC0, hD0] using hUcov
      exact (Finset.card_le_card hsub).trans (hAcard.trans (by omega))
    · have hA0 : UA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      by_cases hB : UB.Nonempty
      · obtain ⟨pB, hpB⟩ := hB
        by_cases hC : UC.Nonempty
        · obtain ⟨pC, hpC⟩ := hC
          have hD0 : UD = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr (fun pD hpD => hBCD pB hpB pC hpC pD hpD)
          have hsub : U ⊆ UB ∪ UC := by simpa [hA0, hD0] using hUcov
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_union_le UB UC).trans (by omega))
        · have hC0 : UC = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
          have hsub : U ⊆ UB ∪ UD := by simpa [hA0, hC0] using hUcov
          exact (Finset.card_le_card hsub).trans
            ((Finset.card_union_le UB UD).trans (by omega))
      · have hB0 : UB = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
        have hsub : U ⊆ UC ∪ UD := by simpa [hA0, hB0] using hUcov
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le UC UD).trans (by omega))
  have hTle : T.card ≤ U.card + 2 := by
    have hsub : ({z0, z1} : Finset (Fin 2 → K)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h := Finset.card_sdiff_add_card_eq_card hsub
    change U.card + ({z0, z1} : Finset (Fin 2 → K)).card = T.card at h
    have hpair : ({z0, z1} : Finset (Fin 2 → K)).card ≤ 2 := Finset.card_le_two
    omega
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_496608.main := by
  intro h1 h2
  obtain ⟨C, hCpos, hC⟩ := h1
  refine ⟨max C 2, lt_of_lt_of_le (by omega : 0 < 2) (le_max_right C 2), ?_⟩
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨5, ?_⟩
    intro K _ hchar S hS
    have hle := card_le_two_of_dim_one hchar hS
    have hmax : 2 ≤ max C 2 := le_max_right C 2
    nlinarith
  · by_cases hn2 : n = 2
    · subst hn2
      refine ⟨5, ?_⟩
      intro K _ hchar S hS
      have hle := card_le_four_of_dim_two hchar hS
      have hmax : 2 ≤ max C 2 := le_max_right C 2
      nlinarith
    · have hn3 : 3 ≤ n := by omega
      have hCn2 : 2 ≤ C * n := by nlinarith
      obtain ⟨p₀, hp₀⟩ := h2 n (C * n) hn3 hCn2 (hC n hn3)
      refine ⟨p₀, ?_⟩
      intro K _ hchar S hS
      by_cases hsmall : S.card ≤ 1
      · have hmax : 2 ≤ max C 2 := le_max_right C 2
        nlinarith
      · obtain ⟨T, hcardT, h0, h1', hT⟩ := exists_normalized hS (by omega)
        have hTle := hp₀ K hchar T h0 h1' hT
        have hmax : C ≤ max C 2 := le_max_left C 2
        have hmul : C * n ≤ max C 2 * n := Nat.mul_le_mul_right n hmax
        omega

end OMA.R_mo_496608_R2
