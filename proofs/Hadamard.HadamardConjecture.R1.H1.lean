import OMAReductions.R_Hadamard_HadamardConjecture_R1
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

-- Step Hadamard.HadamardConjecture.R1.H1: hypothesis H1 of reduction Hadamard.HadamardConjecture.R1
-- Credit: @EtienneLefranc
-- Paley I construction: Hadamard matrix of order q + 1 for every prime power q ≡ 3 (mod 4).

namespace OMA.PaleyI

open Matrix

section FiniteFieldLemmas

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

lemma chi_inv {a : F} (ha : a ≠ 0) : quadraticChar F a⁻¹ = quadraticChar F a := by
  have hmul : quadraticChar F a * quadraticChar F a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  rcases quadraticChar_dichotomy ha with h | h <;> rw [h] at hmul <;> omega

lemma chi_sum_shift (hF : ringChar F ≠ 2) (y : F) :
    ∑ a : F, quadraticChar F (a - y) = 0 := by
  exact (Equiv.sum_comp (Equiv.subRight y) (fun a : F => quadraticChar F a)).trans
    (quadraticChar_sum_zero hF)

lemma chi_skew (hmod : Fintype.card F % 4 = 3) (a b : F) :
    quadraticChar F (b - a) = - quadraticChar F (a - b) := by
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
    omega
  have hba : b - a = (-1 : F) * (a - b) := by ring
  rw [hba, map_mul, hneg]
  ring

lemma chi_jacobsthal_ne (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ a : F, quadraticChar F (a - x) * quadraticChar F (a - y) = -1 := by
  let d : F := x - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy
  have hshift :
      ∑ a : F, quadraticChar F (a - x) * quadraticChar F (a - y) =
        ∑ u : F, quadraticChar F u * quadraticChar F (u + d) := by
    have h := Equiv.sum_comp (Equiv.addRight x)
      (fun a : F => quadraticChar F (a - x) * quadraticChar F (a - y))
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    show quadraticChar F (u + x - x) * quadraticChar F (u + x - y) = _
    have : u + x - y = u + d := by simp only [d]; ring
    rw [add_sub_cancel_right, this]
  rw [hshift]
  have herase0 :
      ∑ u : F, quadraticChar F u * quadraticChar F (u + d) =
        ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F u * quadraticChar F (u + d) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
    simp [quadraticChar_zero]
  rw [herase0]
  have hrew :
      ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F u * quadraticChar F (u + d) =
        ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * u⁻¹) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    rw [← chi_inv hu0, ← map_mul]
    congr 1
    rw [mul_add, inv_mul_cancel₀ hu0, mul_comm]
  rw [hrew]
  have hbij :
      ∑ u ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + d * u⁻¹) =
        ∑ v ∈ Finset.univ.erase (1 : F), quadraticChar F v := by
    refine Finset.sum_nbij (fun u => 1 + d * u⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have h2 : d * u⁻¹ = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact hd h3
      · exact hu0 (inv_eq_zero.mp h3)
    · intro u₁ _ u₂ _ h12
      have h2 : d * u₁⁻¹ = d * u₂⁻¹ := by linear_combination h12
      have h3 : u₁⁻¹ = u₂⁻¹ := mul_left_cancel₀ hd h2
      exact inv_injective h3
    · intro v hv
      have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
      have hv1' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
      refine ⟨d * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hd (inv_ne_zero hv1'), Finset.mem_univ _⟩, ?_⟩
      simp only [mul_inv, inv_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      ring
    · intro u _
      rfl
  rw [hbij]
  have hsum := Finset.add_sum_erase Finset.univ (fun v : F => quadraticChar F v) (Finset.mem_univ (1 : F))
  rw [quadraticChar_sum_zero hF, map_one] at hsum
  omega

lemma chi_jacobsthal_eq (x : F) :
    ∑ a : F, quadraticChar F (a - x) * quadraticChar F (a - x) = (Fintype.card F : ℤ) - 1 := by
  have herase :
      ∑ a : F, quadraticChar F (a - x) * quadraticChar F (a - x) =
        ∑ a ∈ Finset.univ.erase x, quadraticChar F (a - x) * quadraticChar F (a - x) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    simp [quadraticChar_zero]
  rw [herase]
  have hones :
      ∑ a ∈ Finset.univ.erase x, quadraticChar F (a - x) * quadraticChar F (a - x) =
        ∑ _a ∈ Finset.univ.erase x, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hax : a - x ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ha).1
    rw [← sq, quadraticChar_sq_one hax]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Nat.cast_sub hpos, Nat.cast_one]

def paley1Mat (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  fun i j => match i, j with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some a, some b => (if a = b then (1 : ℝ) else 0) + (quadraticChar F (a - b) : ℝ)

lemma paley1Mat_entries (i j : Option F) :
    paley1Mat F i j ∈ ({1, -1} : Finset ℝ) := by
  cases i with
  | none =>
    cases j with
    | none => simp [paley1Mat]
    | some _ => simp [paley1Mat]
  | some a =>
    cases j with
    | none => simp [paley1Mat]
    | some b =>
      simp only [paley1Mat]
      by_cases hab : a = b
      · subst hab
        simp [quadraticChar_zero]
      · simp only [hab, ↓reduceIte, zero_add, Finset.mem_insert, Finset.mem_singleton]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h

lemma paley1Mat_orth (hF : ringChar F ≠ 2) (hmod : Fintype.card F % 4 = 3) :
    (paley1Mat F)ᵀ * paley1Mat F = diagonal (fun _ : Option F => ((Fintype.card F + 1 : ℕ) : ℝ)) := by
  ext i j
  rw [mul_apply, diagonal_apply]
  simp only [transpose_apply, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none =>
      simp [paley1Mat]
      ring
    | some y =>
      simp only [paley1Mat, reduceCtorEq, ↓reduceIte]
      have h1 : ∑ a : F, (-1 : ℝ) * ((if a = y then (1 : ℝ) else 0) + (quadraticChar F (a - y) : ℝ)) =
          - (∑ a : F, if a = y then (1 : ℝ) else 0) - ∑ a : F, (quadraticChar F (a - y) : ℝ) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [h1]
      have h2 : ∑ a : F, (if a = y then (1 : ℝ) else 0) = 1 := by simp
      have h3 : ∑ a : F, (quadraticChar F (a - y) : ℝ) = 0 := by
        exact_mod_cast chi_sum_shift hF y
      rw [h2, h3]
      ring
  | some x =>
    cases j with
    | none =>
      simp only [paley1Mat, reduceCtorEq, ↓reduceIte]
      have h1 : ∑ a : F, ((if a = x then (1 : ℝ) else 0) + (quadraticChar F (a - x) : ℝ)) * (-1 : ℝ) =
          - (∑ a : F, if a = x then (1 : ℝ) else 0) - ∑ a : F, (quadraticChar F (a - x) : ℝ) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [h1]
      have h2 : ∑ a : F, (if a = x then (1 : ℝ) else 0) = 1 := by simp
      have h3 : ∑ a : F, (quadraticChar F (a - x) : ℝ) = 0 := by
        exact_mod_cast chi_sum_shift hF x
      rw [h2, h3]
      ring
    | some y =>
      simp only [paley1Mat, Option.some.injEq]
      have hexp :
          ∑ a : F,
              ((if a = x then (1 : ℝ) else 0) + (quadraticChar F (a - x) : ℝ)) *
              ((if a = y then (1 : ℝ) else 0) + (quadraticChar F (a - y) : ℝ)) =
            (∑ a : F, (if a = x then (1 : ℝ) else 0) * (if a = y then (1 : ℝ) else 0)) +
            (∑ a : F, (if a = x then (1 : ℝ) else 0) * (quadraticChar F (a - y) : ℝ)) +
            (∑ a : F, (quadraticChar F (a - x) : ℝ) * (if a = y then (1 : ℝ) else 0)) +
            (∑ a : F, (quadraticChar F (a - x) : ℝ) * (quadraticChar F (a - y) : ℝ)) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [hexp]
      have hs1 : ∑ a : F, (if a = x then (1 : ℝ) else 0) * (if a = y then (1 : ℝ) else 0) =
          if x = y then 1 else 0 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs2 : ∑ a : F, (if a = x then (1 : ℝ) else 0) * (quadraticChar F (a - y) : ℝ) =
          (quadraticChar F (x - y) : ℝ) := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs3 : ∑ a : F, (quadraticChar F (a - x) : ℝ) * (if a = y then (1 : ℝ) else 0) =
          (quadraticChar F (y - x) : ℝ) := by
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hskew : (quadraticChar F (y - x) : ℝ) = - (quadraticChar F (x - y) : ℝ) := by
        exact_mod_cast chi_skew hmod x y
      rw [hs1, hs2, hs3, hskew]
      by_cases hxy : x = y
      · subst hxy
        have hs4 : ∑ a : F, (quadraticChar F (a - x) : ℝ) * (quadraticChar F (a - x) : ℝ) =
            (Fintype.card F : ℝ) - 1 := by
          exact_mod_cast chi_jacobsthal_eq x
        rw [hs4]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        ring
      · have hs4 : ∑ a : F, (quadraticChar F (a - x) : ℝ) * (quadraticChar F (a - y) : ℝ) = -1 := by
          exact_mod_cast chi_jacobsthal_ne hF hxy
        rw [hs4]
        simp only [hxy, ↓reduceIte]
        ring

end FiniteFieldLemmas

end OMA.PaleyI

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1.H1 := by
  intro q hq hmod
  rw [isPrimePow_nat_iff] at hq
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, _instField, _instFin, hcard⟩ :
      ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = p ^ n := by
    refine ⟨GaloisField p n, inferInstance, Fintype.ofFinite _, ?_⟩
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p n hn.ne'
  classical
  have hmodF : Fintype.card F % 4 = 3 := by rw [hcard]; exact hmod
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    have hodd := Nat.odd_of_mod_four_eq_three hmodF
    omega
  let e : Fin (p ^ n + 1) ≃ Option F :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_option, hcard])).symm
  refine ⟨(OMA.PaleyI.paley1Mat F).submatrix e e, ?_, ?_⟩
  · intro i j
    exact OMA.PaleyI.paley1Mat_entries (e i) (e j)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      OMA.PaleyI.paley1Mat_orth hF hmodF, Matrix.submatrix_diagonal_equiv]
    rw [hcard, ← Matrix.diagonal_natCast]
    rfl
