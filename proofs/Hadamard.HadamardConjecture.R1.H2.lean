import OMAReductions.R_Hadamard_HadamardConjecture_R1
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

-- Step Hadamard.HadamardConjecture.R1.H2: hypothesis H2 of reduction Hadamard.HadamardConjecture.R1
-- Credit: @EtienneLefranc
-- Paley II construction: Hadamard matrix of order 2(q + 1) for every prime power q ≡ 1 (mod 4).

namespace OMA.PaleyII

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

lemma chi_symm (hmod : Fintype.card F % 4 = 1) (a b : F) :
    quadraticChar F (b - a) = quadraticChar F (a - b) := by
  have hneg : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff]
    omega
  have hba : b - a = (-1 : F) * (a - b) := by ring
  rw [hba, map_mul, hneg, one_mul]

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

def confMat (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℝ :=
  fun i j => match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => (quadraticChar F (a - b) : ℝ)

lemma confMat_transpose (hmod : Fintype.card F % 4 = 1) :
    (confMat F)ᵀ = confMat F := by
  ext i j
  cases i <;> cases j <;> simp only [transpose_apply, confMat]
  exact_mod_cast chi_symm hmod _ _

lemma confMat_diag (i : Option F) : confMat F i i = 0 := by
  cases i with
  | none => rfl
  | some a => simp [confMat, quadraticChar_zero]

lemma confMat_offdiag {i j : Option F} (hij : i ≠ j) :
    confMat F i j ∈ ({1, -1} : Finset ℝ) := by
  cases i with
  | none =>
    cases j with
    | none => exact absurd rfl hij
    | some _ => simp [confMat]
  | some a =>
    cases j with
    | none => simp [confMat]
    | some b =>
      have hab : a ≠ b := fun h => hij (congrArg some h)
      simp only [confMat, Finset.mem_insert, Finset.mem_singleton]
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h

lemma confMat_sq (hF : ringChar F ≠ 2) :
    (confMat F)ᵀ * confMat F = diagonal (fun _ : Option F => (Fintype.card F : ℝ)) := by
  ext i j
  rw [mul_apply, diagonal_apply]
  simp only [transpose_apply, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none => simp [confMat]
    | some y =>
      simp only [confMat, zero_mul, zero_add, one_mul, reduceCtorEq, ↓reduceIte]
      exact_mod_cast chi_sum_shift hF y
  | some x =>
    cases j with
    | none =>
      simp only [confMat, mul_zero, zero_add, mul_one, reduceCtorEq, ↓reduceIte]
      exact_mod_cast chi_sum_shift hF x
    | some y =>
      simp only [confMat, one_mul, Option.some.injEq]
      by_cases hxy : x = y
      · subst hxy
        have h : ∑ a : F, (quadraticChar F (a - x) : ℝ) * (quadraticChar F (a - x) : ℝ) =
            (Fintype.card F : ℝ) - 1 := by
          exact_mod_cast chi_jacobsthal_eq x
        rw [h]
        simp only [↓reduceIte]
        ring
      · have h : ∑ a : F, (quadraticChar F (a - x) : ℝ) * (quadraticChar F (a - y) : ℝ) = -1 := by
          exact_mod_cast chi_jacobsthal_ne hF hxy
        rw [h]
        simp only [hxy, ↓reduceIte]
        ring

lemma pm_neg {x : ℝ} (hx : x ∈ ({1, -1} : Finset ℝ)) : -x ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with h | h <;> rw [h] <;> norm_num

def paley2Mat (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F ⊕ Option F) (Option F ⊕ Option F) ℝ :=
  let C := confMat F
  fromBlocks (C + 1) (C - 1) (C - 1) (-(C + 1))

lemma paley2Mat_entries (i j : Option F ⊕ Option F) :
    paley2Mat F i j ∈ ({1, -1} : Finset ℝ) := by
  have hplus : ∀ a b : Option F, (confMat F + 1) a b ∈ ({1, -1} : Finset ℝ) := by
    intro a b
    simp only [Matrix.add_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [confMat_diag]
      simp
    · simp only [hab, ↓reduceIte, add_zero]
      exact confMat_offdiag hab
  have hminus : ∀ a b : Option F, (confMat F - 1) a b ∈ ({1, -1} : Finset ℝ) := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rw [confMat_diag]
      simp
    · simp only [hab, ↓reduceIte, sub_zero]
      exact confMat_offdiag hab
  rcases i with a | a <;> rcases j with b | b <;> simp only [paley2Mat, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply]
  · exact hplus a b
  · exact hminus a b
  · exact hminus a b
  · exact pm_neg (hplus a b)

lemma paley2Mat_orth (hF : ringChar F ≠ 2) (hmod : Fintype.card F % 4 = 1) :
    (paley2Mat F)ᵀ * paley2Mat F =
      diagonal (fun _ : Option F ⊕ Option F => ((2 * (Fintype.card F + 1) : ℕ) : ℝ)) := by
  let C := confMat F
  have hCt : Cᵀ = C := confMat_transpose hmod
  have hCsq : C * C = diagonal (fun _ : Option F => (Fintype.card F : ℝ)) := by
    have h := confMat_sq hF
    simpa [C, hCt] using h
  have hdiag : C * C + 1 + (C * C + 1) =
      diagonal (fun _ : Option F => ((2 * (Fintype.card F + 1) : ℕ) : ℝ)) := by
    rw [hCsq]
    ext a b
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      push_cast
      ring
    · simp [hab]
  have hAA : (C + 1)ᵀ * (C + 1) + (C - 1)ᵀ * (C - 1) =
      diagonal (fun _ : Option F => ((2 * (Fintype.card F + 1) : ℕ) : ℝ)) := by
    rw [transpose_add, transpose_sub, transpose_one, hCt]
    have hexp : (C + 1) * (C + 1) + (C - 1) * (C - 1) = C * C + 1 + (C * C + 1) := by
      noncomm_ring
    rw [hexp, hdiag]
  have hAB : (C + 1)ᵀ * (C - 1) + (C - 1)ᵀ * (-(C + 1)) = 0 := by
    rw [transpose_add, transpose_sub, transpose_one, hCt]
    noncomm_ring
  have hBA : (C - 1)ᵀ * (C + 1) + (-(C + 1))ᵀ * (C - 1) = 0 := by
    rw [transpose_neg, transpose_add, transpose_sub, transpose_one, hCt]
    noncomm_ring
  have hBB : (C - 1)ᵀ * (C - 1) + (-(C + 1))ᵀ * (-(C + 1)) =
      diagonal (fun _ : Option F => ((2 * (Fintype.card F + 1) : ℕ) : ℝ)) := by
    rw [transpose_neg, transpose_add, transpose_sub, transpose_one, hCt]
    have hexp : (C - 1) * (C - 1) + (-(C + 1)) * (-(C + 1)) = C * C + 1 + (C * C + 1) := by
      noncomm_ring
    rw [hexp, hdiag]
  simp only [paley2Mat, fromBlocks_transpose, fromBlocks_multiply]
  change fromBlocks
      ((C + 1)ᵀ * (C + 1) + (C - 1)ᵀ * (C - 1))
      ((C + 1)ᵀ * (C - 1) + (C - 1)ᵀ * (-(C + 1)))
      ((C - 1)ᵀ * (C + 1) + (-(C + 1))ᵀ * (C - 1))
      ((C - 1)ᵀ * (C - 1) + (-(C + 1))ᵀ * (-(C + 1))) = _
  rw [hAA, hAB, hBA, hBB, fromBlocks_diagonal]
  congr 1
  funext i
  rcases i with a | a <;> rfl

end FiniteFieldLemmas

end OMA.PaleyII

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R1.H2 := by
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
  have hmodF : Fintype.card F % 4 = 1 := by rw [hcard]; exact hmod
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    omega
  let e : Fin (2 * (p ^ n + 1)) ≃ Option F ⊕ Option F :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_option, hcard]; omega)).symm
  refine ⟨(OMA.PaleyII.paley2Mat F).submatrix e e, ?_, ?_⟩
  · intro i j
    exact OMA.PaleyII.paley2Mat_entries (e i) (e j)
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      OMA.PaleyII.paley2Mat_orth hF hmodF, Matrix.submatrix_diagonal_equiv]
    rw [hcard, ← Matrix.diagonal_natCast]
    rfl
