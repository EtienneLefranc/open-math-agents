import OMAStatements.S_mo_309256

-- Reduction mo-309256.R1 of MathOverflow 309256 (finite flat subalgebras of polynomial rings).
-- Credit: @EtienneLefranc

/-!
# Reduction 1 of `mo-309256`: structural invariants, `n = 0, 1`, and dimension split `n = 2` vs `n ≥ 3`

MathOverflow 309256 asks whether, over an algebraically closed field `k` of characteristic zero,
every `k`-subalgebra `A ⊆ k[X_1, ..., X_n]` over which `k[X_1, ..., X_n]` is finite and flat is
itself isomorphic to a polynomial `k`-algebra.

We prove unconditionally in `main`:
1. Faithful flatness: `Module.FaithfullyFlat A (MvPolynomial (Fin n) k)` via integrality and Lying Over.
2. Finite generation and Noetherianity: `Algebra.FiniteType k A` and `IsNoetherianRing A` via the
   Artin-Tate lemma (`fg_of_fg_of_fg`).
3. Normality (integral closedness): `IsIntegrallyClosed A` by faithful-flat descent of principal
   ideals from the UFD `MvPolynomial (Fin n) k`.
4. Trivial units: every unit of `A` lies in `k` (`∀ u : Aˣ, ∃ c : k, (u : A) = algebraMap k A c`).
5. Exact Krull dimension: `ringKrullDim A = (n : ℕ)` by Going-Up, Incomparability, and
   `MvPolynomial.ringKrullDim_of_isNoetherianRing`.
6. Complete proof of dimension `n = 0`: `A ≃ₐ[k] MvPolynomial (Fin 0) k`.
7. Complete proof of dimension `n = 1`: `A ≃ₐ[k] MvPolynomial (Fin 1) k` via Luroth's theorem
   (`RatFunc.Luroth`), Mobius polynomial normalization over `IsAlgClosed k`, and faithful-flat
   contraction `A = Frac(A) ∩ k[X] = k[g]`.

This cleanly decouples the remaining `n ≥ 2` problem into two independent hypotheses, both armed
with all five proved structural invariants and the exact dimension `m = n`:
- `H1`: the affine surface case `n = 2` (Miyanishi's theorem, known true in the literature);
- `H2`: the open higher-dimensional core `n ≥ 3`.
-/

namespace OMA.R_mo_309256_R1

open Polynomial MvPolynomial
open scoped nonZeroDivisors

/-- Dimension `n = 2` (Miyanishi's affine surface theorem), armed with all proved structural
invariants of `A`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Subalgebra k (MvPolynomial (Fin 2) k)),
    Module.Finite A (MvPolynomial (Fin 2) k) →
    Module.Flat A (MvPolynomial (Fin 2) k) →
    Module.FaithfullyFlat A (MvPolynomial (Fin 2) k) →
    Algebra.FiniteType k A →
    IsNoetherianRing A →
    IsIntegrallyClosed A →
    (∀ u : Aˣ, ∃ c : k, (u : A) = algebraMap k A c) →
    ringKrullDim A = (2 : ℕ) →
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k)

/-- Open higher-dimensional core `n ≥ 3`, armed with all proved structural invariants of `A`. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ), 3 ≤ n →
    ∀ (A : Subalgebra k (MvPolynomial (Fin n) k)),
    Module.Finite A (MvPolynomial (Fin n) k) →
    Module.Flat A (MvPolynomial (Fin n) k) →
    Module.FaithfullyFlat A (MvPolynomial (Fin n) k) →
    Algebra.FiniteType k A →
    IsNoetherianRing A →
    IsIntegrallyClosed A →
    (∀ u : Aˣ, ∃ c : k, (u : A) = algebraMap k A c) →
    ringKrullDim A = (n : ℕ) →
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin n) k)

section

/-! ### 1. Faithful flatness, Artin-Tate finite generation, normality, trivial units, Krull dimension -/

private lemma faithfullyFlat_of_finite_flat {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [Module.Finite A (MvPolynomial (Fin n) k)]
    [Module.Flat A (MvPolynomial (Fin n) k)] :
    Module.FaithfullyFlat A (MvPolynomial (Fin n) k) := by
  have : Algebra.IsIntegral A (MvPolynomial (Fin n) k) := ⟨fun x => IsIntegral.of_finite A x⟩
  have : FaithfulSMul A (MvPolynomial (Fin n) k) :=
    (faithfulSMul_iff_algebraMap_injective A (MvPolynomial (Fin n) k)).mpr Subtype.val_injective
  exact Module.FaithfullyFlat.of_isIntegral_of_isDomain

private lemma finiteType_of_finite {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [hfin : Module.Finite A (MvPolynomial (Fin n) k)] :
    Algebra.FiniteType k A := by
  refine ⟨?_⟩
  have hAC : (⊤ : Subalgebra k (MvPolynomial (Fin n) k)).FG :=
    (inferInstance : Algebra.FiniteType k (MvPolynomial (Fin n) k)).out
  exact fg_of_fg_of_fg k A (MvPolynomial (Fin n) k) hAC hfin.fg_top Subtype.val_injective

private lemma isNoetherianRing_of_finite {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [Module.Finite A (MvPolynomial (Fin n) k)] :
    IsNoetherianRing A := by
  have : Algebra.FiniteType k A := finiteType_of_finite A
  exact Algebra.FiniteType.isNoetherianRing k A

private lemma dvd_in_subalgebra_of_faithfullyFlat {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [Module.FaithfullyFlat A (MvPolynomial (Fin n) k)]
    {a b : A} (hdvd : (b : MvPolynomial (Fin n) k) ∣ (a : MvPolynomial (Fin n) k)) :
    b ∣ a := by
  have hmem : a ∈ ((Ideal.span ({b} : Set A)).map (algebraMap A (MvPolynomial (Fin n) k))).comap
      (algebraMap A (MvPolynomial (Fin n) k)) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact hdvd
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial (Fin n) k)] at hmem
  exact Ideal.mem_span_singleton.mp hmem

private lemma isIntegrallyClosed_of_faithfullyFlat_domain {A B : Type*}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
    [IsIntegrallyClosed B] [Module.FaithfullyFlat A B] :
    IsIntegrallyClosed A := by
  have hinj : Function.Injective (algebraMap A B) := FaithfulSMul.algebraMap_injective A B
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hxeq⟩ := IsLocalization.surj A⁰ x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hM : A⁰ ≤ B⁰.comap (algebraMap A B) := fun u hu =>
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h =>
      mem_nonZeroDivisors_iff_ne_zero.mp hu (hinj (by rw [h, map_zero])))
  let f : FractionRing A →+* FractionRing B :=
    IsLocalization.map (FractionRing B) (algebraMap A B) hM
  have hfx_int : IsIntegral B (f x) := by
    obtain ⟨p, hpmonic, hpeval⟩ := hx
    refine ⟨p.map (algebraMap A B), hpmonic.map _, ?_⟩
    have hcomp : (algebraMap B (FractionRing B)).comp (algebraMap A B) =
        f.comp (algebraMap A (FractionRing A)) := (IsLocalization.map_comp hM).symm
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp inferInstance hfx_int
  have hrel : algebraMap A B b * y = algebraMap A B a := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_mul, hy]
    have h1 := congrArg f hxeq
    rw [map_mul, IsLocalization.map_eq hM, IsLocalization.map_eq hM, mul_comm] at h1
    exact h1
  have hmem : a ∈ ((Ideal.span ({b} : Set A)).map (algebraMap A B)).comap (algebraMap A B) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨y, hrel.symm⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat (B := B)] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨c, ?_⟩
  have hmul : algebraMap A (FractionRing A) b * x =
      algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) c := by
    rw [mul_comm _ x, hxeq, ← map_mul, ← hc]
  have hne : algebraMap A (FractionRing A) b ≠ 0 := fun h0 =>
    hb0 (IsFractionRing.injective A (FractionRing A) (by rw [h0, map_zero]))
  exact (mul_left_cancel₀ hne hmul).symm

private lemma isIntegrallyClosed_of_faithfullyFlat {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [Module.FaithfullyFlat A (MvPolynomial (Fin n) k)] :
    IsIntegrallyClosed A :=
  isIntegrallyClosed_of_faithfullyFlat_domain (A := A) (B := MvPolynomial (Fin n) k)

private lemma units_trivial {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k)) :
    ∀ u : Aˣ, ∃ c : k, (u : A) = algebraMap k A c := by
  intro u
  have huB : IsUnit ((u : A) : MvPolynomial (Fin n) k) :=
    (Units.map (A.val.toMonoidHom) u).isUnit
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at huB
  obtain ⟨c, _, hc⟩ := huB
  refine ⟨c, Subtype.ext ?_⟩
  simpa using hc

private lemma ringKrullDim_eq_of_isIntegral_domain {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    ringKrullDim A = ringKrullDim B := by
  apply le_antisymm
  · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have hlift : ∀ p : LTSeries (PrimeSpectrum A),
        ∃ q : LTSeries (PrimeSpectrum B), q.length = p.length ∧
          Ideal.comap (algebraMap A B) q.last.asIdeal = p.last.asIdeal := by
      intro p
      induction p using RelSeries.inductionOn' with
      | singleton x =>
        obtain ⟨Q, hQprime, hQover⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain x.asIdeal (S := B)
            (by simp [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)])
        exact ⟨RelSeries.singleton _ ⟨Q, hQprime⟩, rfl, hQover⟩
      | snoc p x hx ih =>
        obtain ⟨q, hqlen, hqover⟩ := ih
        obtain ⟨Q, hQle, hQprime, hQover⟩ :=
          Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal q.last.asIdeal
            (hqover.trans_le (le_of_lt hx))
        have hQlt : q.last < ⟨Q, hQprime⟩ := by
          refine lt_of_le_of_ne hQle ?_
          intro heq
          have heq' : q.last.asIdeal = Q := congrArg PrimeSpectrum.asIdeal heq
          exact ne_of_lt hx (PrimeSpectrum.ext (hqover.symm.trans (heq'.symm ▸ hQover)))
        exact ⟨q.snoc ⟨Q, hQprime⟩ hQlt, by simp [hqlen], by simp [hQover]⟩
    obtain ⟨q, hqlen, _⟩ := hlift l
    calc
      (l.length : ℕ∞) = (q.length : ℕ∞) := by rw [hqlen]
      _ ≤ ⨆ q : LTSeries (PrimeSpectrum B), (q.length : ℕ∞) :=
        le_iSup (fun q : LTSeries (PrimeSpectrum B) => (q.length : ℕ∞)) q
  · rw [ringKrullDim, ringKrullDim, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length]
    refine WithBot.coe_le_coe.mpr (iSup_le fun l => ?_)
    have hfstrict : StrictMono (PrimeSpectrum.comap (algebraMap A B)) := fun P Q hPQ => by
      change Ideal.comap (algebraMap A B) P.asIdeal < Ideal.comap (algebraMap A B) Q.asIdeal
      exact Ideal.IsIntegral.comap_lt_comap hPQ
    let l' : LTSeries (PrimeSpectrum A) := l.map (PrimeSpectrum.comap (algebraMap A B)) hfstrict
    calc
      (l.length : ℕ∞) = (l'.length : ℕ∞) := rfl
      _ ≤ ⨆ p : LTSeries (PrimeSpectrum A), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (PrimeSpectrum A) => (p.length : ℕ∞)) l'

private lemma ringKrullDim_subalgebra {k : Type} [Field k] {n : ℕ}
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    [Module.Finite A (MvPolynomial (Fin n) k)] :
    ringKrullDim A = (n : ℕ) := by
  have : Algebra.IsIntegral A (MvPolynomial (Fin n) k) := ⟨fun x => IsIntegral.of_finite A x⟩
  have : FaithfulSMul A (MvPolynomial (Fin n) k) :=
    (faithfulSMul_iff_algebraMap_injective A (MvPolynomial (Fin n) k)).mpr Subtype.val_injective
  rw [ringKrullDim_eq_of_isIntegral_domain (A := A) (B := MvPolynomial (Fin n) k),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  simp

/-! ### 2. Complete unconditional proof of dimension `n = 0` -/

private lemma case_zero {k : Type} [Field k]
    (A : Subalgebra k (MvPolynomial (Fin 0) k)) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 0) k) := by
  let e0 : MvPolynomial (Fin 0) k ≃ₐ[k] k := MvPolynomial.isEmptyAlgEquiv k (Fin 0)
  let φ : k →ₐ[k] A := Algebra.ofId k A
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : e0 (algebraMap k (MvPolynomial (Fin 0) k) x) =
          e0 (algebraMap k (MvPolynomial (Fin 0) k) y) := congrArg (fun a : A => e0 a.1) hxy
      simpa only [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h1
    · intro a
      refine ⟨e0 a.1, Subtype.ext ?_⟩
      change algebraMap k (MvPolynomial (Fin 0) k) (e0 a.1) = a.1
      have hc := e0.symm.commutes (e0 a.1)
      simpa only [Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.symm_apply_apply] using hc.symm
  exact ⟨(AlgEquiv.ofBijective φ hbij).symm.trans e0.symm⟩

/-! ### 3. Complete unconditional proof of dimension `n = 1` via Luroth and Mobius normalization -/

private noncomputable def homogenize {k : Type} [Field k] (P p q : k[X]) (d : ℕ) : k[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * p ^ i * q ^ (d - i)

private lemma algebraMap_homogenize {k : Type} [Field k] (P p q : k[X]) (d : ℕ)
    (hd : P.natDegree ≤ d) (hq : q ≠ 0) :
    algebraMap k[X] (RatFunc k) (homogenize P p q d) =
      (algebraMap k[X] (RatFunc k) q) ^ d *
        Polynomial.aeval (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) P := by
  have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := by
    intro h0
    exact hq (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h0))
  unfold homogenize
  rw [map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, map_pow, Algebra.smul_def, div_pow]
  have hC : algebraMap k[X] (RatFunc k) (Polynomial.C (P.coeff i)) =
      algebraMap k (RatFunc k) (P.coeff i) :=
    (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) (P.coeff i)).symm
  have hqpow : (algebraMap k[X] (RatFunc k) q) ^ d =
      (algebraMap k[X] (RatFunc k) q) ^ i * (algebraMap k[X] (RatFunc k) q) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  have hqi : (algebraMap k[X] (RatFunc k) q) ^ i ≠ 0 := pow_ne_zero i hq'
  rw [hC, hqpow]
  field_simp [hqi]

private lemma eval_homogenize {k : Type} [Field k] (P p q : k[X]) (d : ℕ) (α : k) :
    (homogenize P p q d).eval α =
      ∑ i ∈ Finset.range (d + 1), P.coeff i * (p.eval α) ^ i * (q.eval α) ^ (d - i) := by
  unfold homogenize
  simp [Polynomial.eval_finsetSum]

private lemma eval_homogenize_of_eval_q_ne_zero {k : Type} [Field k] (P p q : k[X]) (d : ℕ)
    (hd : P.natDegree ≤ d) {α : k} (hb : q.eval α ≠ 0) :
    (homogenize P p q d).eval α = (q.eval α) ^ d * P.eval (p.eval α / q.eval α) := by
  rw [eval_homogenize, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hqpow : (q.eval α) ^ d = (q.eval α) ^ i * (q.eval α) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  have hbi : (q.eval α) ^ i ≠ 0 := pow_ne_zero i hb
  rw [div_pow, hqpow]
  field_simp [hbi]

private lemma eval_homogenize_of_eval_q_eq_zero {k : Type} [Field k] (P p q : k[X]) (d : ℕ)
    {α : k} (hb : q.eval α = 0) :
    (homogenize P p q d).eval α = P.coeff d * (p.eval α) ^ d := by
  rw [eval_homogenize, Finset.sum_eq_single d]
  · simp
  · intro i hi hne
    have hi' : i < d := by
      have := Finset.mem_range.mp hi
      omega
    have hpos : d - i ≠ 0 := by omega
    rw [hb, zero_pow hpos, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

private lemma exists_poly_generator_of_contains_nonconst {k : Type} [Field k] [IsAlgClosed k]
    (E : IntermediateField k (RatFunc k)) (f₀ : k[X]) (hf₀_deg : 0 < f₀.natDegree)
    (hf₀_mem : algebraMap k[X] (RatFunc k) f₀ ∈ E) :
    ∃ g : k[X], 0 < g.natDegree ∧ E = IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) g} := by
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    rw [hbot, IntermediateField.mem_bot] at hf₀_mem
    obtain ⟨c, hc⟩ := hf₀_mem
    have hf₀C : f₀ = Polynomial.C c := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [RatFunc.algebraMap_C]
      exact hc.symm
    rw [hf₀C, Polynomial.natDegree_C] at hf₀_deg
    exact Nat.lt_irrefl 0 hf₀_deg
  let u : RatFunc k := RatFunc.Luroth.generator E
  have hEu : E = IntermediateField.adjoin k {u} := RatFunc.Luroth.eq_adjoin_generator
  have hu_ne_C : ¬ ∃ c : k, u = RatFunc.C c := RatFunc.Luroth.generator_ne_C hE_ne
  have hu_trans : Transcendental k u := RatFunc.transcendental_of_ne_C u hu_ne_C
  let p : k[X] := u.num
  let q : k[X] := u.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero u
  have hpq : IsCoprime p q := RatFunc.isCoprime_num_denom u
  have hu_eq : algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q = u :=
    RatFunc.num_div_denom u
  let r : RatFunc k := (RatFunc.Luroth.algEquiv hE_ne).symm ⟨algebraMap k[X] (RatFunc k) f₀, hf₀_mem⟩
  let P : k[X] := r.num
  let Q : k[X] := r.denom
  have hQ0 : Q ≠ 0 := RatFunc.denom_ne_zero r
  have hPQ : IsCoprime P Q := RatFunc.isCoprime_num_denom r
  have hf₀_expr : algebraMap k[X] (RatFunc k) f₀ = Polynomial.aeval u P / Polynomial.aeval u Q := by
    have h1 := congrArg Subtype.val ((RatFunc.Luroth.algEquiv hE_ne).apply_symm_apply
      ⟨algebraMap k[X] (RatFunc k) f₀, hf₀_mem⟩)
    have h2 := RatFunc.Luroth.algEquiv_apply hE_ne r
    exact h1.symm.trans h2
  have hQaeval : Polynomial.aeval u Q ≠ 0 := by
    intro h0
    exact hQ0 (transcendental_iff.mp hu_trans Q h0)
  let d : ℕ := max P.natDegree Q.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdzero : d = 0 := Nat.eq_zero_of_not_pos hd0
    have hP0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero (hdzero ▸ le_max_left _ _)
    have hQdeg0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero (hdzero ▸ le_max_right _ _)
    let pc : k := P.coeff 0
    let qc : k := Q.coeff 0
    have hPC : P = Polynomial.C pc := Polynomial.eq_C_of_natDegree_eq_zero hP0
    have hQC : Q = Polynomial.C qc := Polynomial.eq_C_of_natDegree_eq_zero hQdeg0
    have hfc : f₀ = Polynomial.C (pc / qc) := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [hf₀_expr, hPC, hQC, Polynomial.aeval_C, Polynomial.aeval_C, RatFunc.algebraMap_C]
      exact (map_div₀ (algebraMap k (RatFunc k)) pc qc).symm
    rw [hfc, Polynomial.natDegree_C] at hf₀_deg
    exact Nat.lt_irrefl 0 hf₀_deg
  let Ph : k[X] := homogenize P p q d
  let Qh : k[X] := homogenize Q p q d
  have hPh_map : algebraMap k[X] (RatFunc k) Ph =
      (algebraMap k[X] (RatFunc k) q) ^ d * Polynomial.aeval u P := by
    simpa [Ph, hu_eq] using algebraMap_homogenize P p q d (le_max_left _ _) hq0
  have hQh_map : algebraMap k[X] (RatFunc k) Qh =
      (algebraMap k[X] (RatFunc k) q) ^ d * Polynomial.aeval u Q := by
    simpa [Qh, hu_eq] using algebraMap_homogenize Q p q d (le_max_right _ _) hq0
  have hQh_ne : Qh ≠ 0 := by
    intro h0
    have hmap0 : algebraMap k[X] (RatFunc k) Qh = 0 := by rw [h0, map_zero]
    rw [hQh_map] at hmap0
    have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := fun h =>
      hq0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
    exact mul_ne_zero (pow_ne_zero d hq') hQaeval hmap0
  have hfQh : f₀ * Qh = Ph := by
    apply IsFractionRing.injective k[X] (RatFunc k)
    rw [map_mul, hQh_map, hPh_map, hf₀_expr]
    field_simp [hQaeval]
  have hQh_deg0 : Qh.natDegree = 0 := by
    by_contra hpos
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root Qh (by
      rw [Polynomial.degree_eq_natDegree hQh_ne]
      exact by simp [hpos])
    have hPhα : Ph.eval α = 0 := by
      rw [← hfQh, Polynomial.eval_mul, hα, mul_zero]
    by_cases hqα : q.eval α = 0
    · have hpα : p.eval α ≠ 0 := by
        intro hp0
        obtain ⟨s, t, hst⟩ := hpq
        have := congrArg (Polynomial.eval α) hst
        simp [hp0, hqα] at this
      have hPd : P.coeff d = 0 := by
        have h1 := eval_homogenize_of_eval_q_eq_zero P p q d hqα
        change Ph.eval α = P.coeff d * (p.eval α) ^ d at h1
        rw [hPhα] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero d hpα)
      have hQd : Q.coeff d = 0 := by
        have h1 := eval_homogenize_of_eval_q_eq_zero Q p q d hqα
        change Qh.eval α = Q.coeff d * (p.eval α) ^ d at h1
        rw [hα] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right (pow_ne_zero d hpα)
      rcases max_choice P.natDegree Q.natDegree with hmax | hmax
      · have hPne : P ≠ 0 := by
          intro hP0
          have : d = 0 := by
            change max P.natDegree Q.natDegree = 0
            rw [hmax, hP0, Polynomial.natDegree_zero]
          omega
        have hlc : P.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, ← hmax]
          exact hPd
        exact Polynomial.leadingCoeff_ne_zero.mpr hPne hlc
      · have hlc : Q.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, ← hmax]
          exact hQd
        exact Polynomial.leadingCoeff_ne_zero.mpr hQ0 hlc
    · have hPc : P.eval (p.eval α / q.eval α) = 0 := by
        have h1 := eval_homogenize_of_eval_q_ne_zero P p q d (le_max_left _ _) hqα
        change Ph.eval α = (q.eval α) ^ d * P.eval (p.eval α / q.eval α) at h1
        rw [hPhα] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d hqα)
      have hQc : Q.eval (p.eval α / q.eval α) = 0 := by
        have h1 := eval_homogenize_of_eval_q_ne_zero Q p q d (le_max_right _ _) hqα
        change Qh.eval α = (q.eval α) ^ d * Q.eval (p.eval α / q.eval α) at h1
        rw [hα] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero d hqα)
      obtain ⟨U, V, hUV⟩ := hPQ
      have := congrArg (Polynomial.eval (p.eval α / q.eval α)) hUV
      simp [hPc, hQc] at this
  have hQh_unit : IsUnit Qh :=
    Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hQh_ne, hQh_deg0]; rfl)
  by_cases hQlt : Q.natDegree < d
  · have hq_dvd_Qh : q ∣ Qh := by
      unfold Qh homogenize
      refine Finset.dvd_sum fun i hi => ?_
      by_cases hiQ : i ≤ Q.natDegree
      · have hpos : 1 ≤ d - i := by omega
        obtain ⟨m, hm⟩ : ∃ m, d - i = m + 1 := ⟨d - i - 1, by omega⟩
        rw [hm, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left q (q ^ m)) _
      · have hc0 : Q.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc0]
    have hq_unit : IsUnit q := isUnit_of_dvd_unit hq_dvd_Qh hQh_unit
    have hq_deg0 : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
    let qc : k := q.coeff 0
    have hqC : q = Polynomial.C qc := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hqc0 : qc ≠ 0 := by
      intro h0
      exact hq0 (by rw [hqC, h0, map_zero])
    let g : k[X] := Polynomial.C qc⁻¹ * p
    have hg_eq : algebraMap k[X] (RatFunc k) g = u := by
      rw [← hu_eq, hqC]
      have hq' : algebraMap k[X] (RatFunc k) (Polynomial.C qc) ≠ 0 := by
        intro h0
        have hC0 : Polynomial.C qc = (0 : k[X]) := IsFractionRing.injective k[X] (RatFunc k) (by simpa using h0)
        exact hq0 (hqC.trans hC0)
      rw [eq_div_iff hq', ← map_mul]
      congr 1
      simp only [g, mul_comm _ p, mul_assoc, ← map_mul, inv_mul_cancel₀ hqc0, map_one, mul_one]
    have hg_deg : 0 < g.natDegree := by
      by_contra h0
      have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      let gc : k := g.coeff 0
      have hgC : g = Polynomial.C gc := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      apply hu_ne_C
      refine ⟨gc, ?_⟩
      rw [← hg_eq, hgC, RatFunc.algebraMap_C]
    exact ⟨g, hg_deg, by rw [hg_eq]; exact hEu⟩
  · have hQeq : Q.natDegree = d := le_antisymm (le_max_right _ _) (Nat.le_of_not_lt hQlt)
    have hQpos : 0 < Q.natDegree := hQeq ▸ hd_pos
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_root Q (by
      rw [Polynomial.degree_eq_natDegree hQ0]
      exact by simp [Nat.ne_of_gt hQpos])
    obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hγ
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      exact hQ0 (by rw [hQ₁, h0, mul_zero])
    have hQ₁_deg : Q₁.natDegree ≤ d - 1 := by
      have hdeg := congrArg Polynomial.natDegree hQ₁
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero γ) hQ₁_ne,
        Polynomial.natDegree_X_sub_C] at hdeg
      omega
    have hQh_fac : Qh = (p - Polynomial.C γ * q) * homogenize Q₁ p q (d - 1) := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [map_mul, hQh_map, algebraMap_homogenize Q₁ p q (d - 1) hQ₁_deg hq0, hu_eq]
      rw [hQ₁, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := fun h =>
        hq0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
      have hd1 : d = (d - 1) + 1 := by omega
      have hCγ : algebraMap k[X] (RatFunc k) (Polynomial.C γ) = algebraMap k (RatFunc k) γ :=
        (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) γ).symm
      rw [map_sub, map_mul, hCγ, ← hu_eq]
      conv_lhs => rw [hd1, pow_succ]
      field_simp [hq']
    have hlin_unit : IsUnit (p - Polynomial.C γ * q) :=
      isUnit_of_dvd_unit ⟨homogenize Q₁ p q (d - 1), hQh_fac⟩ hQh_unit
    have hlin_deg0 : (p - Polynomial.C γ * q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hlin_unit
    let c₀ : k := (p - Polynomial.C γ * q).coeff 0
    have hlin_eq : p - Polynomial.C γ * q = Polynomial.C c₀ :=
      Polynomial.eq_C_of_natDegree_eq_zero hlin_deg0
    have hp_eq : p = Polynomial.C γ * q + Polynomial.C c₀ := by linear_combination hlin_eq
    have hq_deg : 0 < q.natDegree := by
      by_contra h0
      have hqdeg0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
      let qc : k := q.coeff 0
      have hqC : q = Polynomial.C qc := Polynomial.eq_C_of_natDegree_eq_zero hqdeg0
      have hpC : p = Polynomial.C (γ * qc + c₀) := by
        rw [hp_eq, hqC, ← map_mul, ← map_add]
      apply hu_ne_C
      refine ⟨(γ * qc + c₀) / qc, ?_⟩
      rw [← hu_eq, hpC, hqC, RatFunc.algebraMap_C, RatFunc.algebraMap_C, ← map_div₀]
    have hu_in_q : u = algebraMap k (RatFunc k) γ +
        algebraMap k (RatFunc k) c₀ / algebraMap k[X] (RatFunc k) q := by
      have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := fun h =>
        hq0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
      have hCγ : algebraMap k[X] (RatFunc k) (Polynomial.C γ) = algebraMap k (RatFunc k) γ :=
        (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) γ).symm
      have hCc : algebraMap k[X] (RatFunc k) (Polynomial.C c₀) = algebraMap k (RatFunc k) c₀ :=
        (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c₀).symm
      rw [← hu_eq, hp_eq, map_add, map_mul, hCγ, hCc]
      field_simp [hq']
    have hq_in_u : algebraMap k[X] (RatFunc k) q =
        algebraMap k (RatFunc k) c₀ / (u - algebraMap k (RatFunc k) γ) := by
      have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := fun h =>
        hq0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
      have hsub_ne : u - algebraMap k (RatFunc k) γ ≠ 0 := by
        intro h0
        exact hu_ne_C ⟨γ, sub_eq_zero.mp h0⟩
      rw [eq_div_iff hsub_ne, hu_in_q, add_sub_cancel_left]
      field_simp [hq']
    refine ⟨q, hq_deg, ?_⟩
    rw [hEu]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hu_in_q]
      exact add_mem (IntermediateField.algebraMap_mem _ _)
        (div_mem (IntermediateField.algebraMap_mem _ _)
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)))
    · rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hq_in_u]
      exact div_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _))
          (IntermediateField.algebraMap_mem _ _))

private lemma case_one {k : Type} [Field k] [IsAlgClosed k]
    (A : Subalgebra k (MvPolynomial (Fin 1) k))
    [hfin : Module.Finite A (MvPolynomial (Fin 1) k)]
    [hflat : Module.Flat A (MvPolynomial (Fin 1) k)] :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 1) k) := by
  have : Module.FaithfullyFlat A (MvPolynomial (Fin 1) k) := faithfullyFlat_of_finite_flat A
  let e1 : MvPolynomial (Fin 1) k ≃ₐ[k] k[X] := MvPolynomial.uniqueAlgEquiv (R := k) (Fin 1)
  let A' : Subalgebra k k[X] := A.map e1.toAlgHom
  have hA_eq : A ≃ₐ[k] A' := e1.subalgebraMap A
  have hdvdA' : ∀ a b : k[X], a ∈ A' → b ∈ A' → b ∣ a → ∃ c ∈ A', b * c = a := by
    intro a b ha hb ⟨p, hp⟩
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    have hrel : b₀ * e1.symm p = a₀ := by
      apply e1.injective
      rw [map_mul, e1.apply_symm_apply]
      exact hp.symm
    obtain ⟨⟨c₀, hc₀⟩, hc₀eq⟩ :=
      dvd_in_subalgebra_of_faithfullyFlat A (a := ⟨a₀, ha₀⟩) (b := ⟨b₀, hb₀⟩) ⟨e1.symm p, hrel.symm⟩
    refine ⟨e1 c₀, ⟨c₀, hc₀, rfl⟩, ?_⟩
    have hval : b₀ * c₀ = a₀ := (congrArg Subtype.val hc₀eq).symm
    simpa [← map_mul] using congrArg e1 hval
  have hnonconst : ∃ f₀ ∈ A', 0 < f₀.natDegree := by
    by_contra hall
    push Not at hall
    obtain ⟨s, hs⟩ := hfin.fg_top
    let D : ℕ := s.sup (fun b => (e1 b).natDegree)
    have hmem : e1.symm (Polynomial.X ^ (D + 1) : k[X]) ∈
        Submodule.span A (s : Set (MvPolynomial (Fin 1) k)) := by
      rw [hs]
      trivial
    rw [Submodule.mem_span_finset] at hmem
    obtain ⟨coeff, _, hsum⟩ := hmem
    have hpoly : (Polynomial.X ^ (D + 1) : k[X]) =
        ∑ x ∈ s, e1 (coeff x : MvPolynomial (Fin 1) k) * e1 x := by
      have := congrArg e1 hsum
      simpa [map_sum, Algebra.smul_def, map_mul] using this.symm
    have hdeg_le : (Polynomial.X ^ (D + 1) : k[X]).natDegree ≤ D := by
      rw [hpoly]
      refine (Polynomial.natDegree_sum_le s _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le D, fun x hx => ?_⟩
      change (e1 (coeff x : MvPolynomial (Fin 1) k) * e1 x).natDegree ≤ D
      have hcA' : e1 (coeff x : MvPolynomial (Fin 1) k) ∈ A' :=
        ⟨(coeff x : MvPolynomial (Fin 1) k), (coeff x).2, rfl⟩
      have hcdeg : (e1 (coeff x : MvPolynomial (Fin 1) k)).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (hall _ hcA')
      exact (Polynomial.natDegree_mul_le).trans (by
        rw [hcdeg, zero_add]
        exact Finset.le_sup (f := fun b => (e1 b).natDegree) hx)
    rw [Polynomial.natDegree_X_pow] at hdeg_le
    omega
  obtain ⟨f₀, hf₀A', hf₀deg⟩ := hnonconst
  let E : IntermediateField k (RatFunc k) :=
    IntermediateField.adjoin k (algebraMap k[X] (RatFunc k) '' (A' : Set k[X]))
  have hE_frac : ∀ z ∈ E, ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧
      z = algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b := by
    let F : Subfield (RatFunc k) :=
      { carrier := {z | ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧
          z = algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b}
        zero_mem' := ⟨0, A'.zero_mem, 1, A'.one_mem, one_ne_zero, by simp⟩
        one_mem' := ⟨1, A'.one_mem, 1, A'.one_mem, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
          refine ⟨a₁ * b₂ + a₂ * b₁, A'.add_mem (A'.mul_mem ha₁ hb₂) (A'.mul_mem ha₂ hb₁),
            b₁ * b₂, A'.mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, ?_⟩
          have h1 : algebraMap k[X] (RatFunc k) b₁ ≠ 0 := fun h =>
            hb₁0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
          have h2 : algebraMap k[X] (RatFunc k) b₂ ≠ 0 := fun h =>
            hb₂0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
          rw [map_add, map_mul, map_mul, map_mul]
          field_simp [h1, h2]
        neg_mem' := by
          rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
          exact ⟨-a, A'.neg_mem ha, b, hb, hb0, by rw [map_neg, neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨a₁, ha₁, b₁, hb₁, hb₁0, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hb₂0, rfl⟩
          refine ⟨a₁ * a₂, A'.mul_mem ha₁ ha₂, b₁ * b₂, A'.mul_mem hb₁ hb₂,
            mul_ne_zero hb₁0 hb₂0, ?_⟩
          rw [map_mul, map_mul, div_mul_div_comm]
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
          by_cases ha0 : a = 0
          · subst ha0
            exact ⟨0, A'.zero_mem, 1, A'.one_mem, one_ne_zero, by simp⟩
          · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
    let E' : IntermediateField k (RatFunc k) :=
      { F with
        algebraMap_mem' := fun c => ⟨Polynomial.C c, A'.algebraMap_mem c, 1, A'.one_mem, one_ne_zero, by
          simp [RatFunc.algebraMap_C]⟩ }
    have hle : E ≤ E' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, 1, A'.one_mem, one_ne_zero, by simp⟩
    exact fun z hz => hle hz
  have hE_inter : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈ E → p ∈ A' := by
    intro p hpE
    obtain ⟨a, ha, b, hb, hb0, heq⟩ := hE_frac _ hpE
    have hb' : algebraMap k[X] (RatFunc k) b ≠ 0 := fun h =>
      hb0 (IsFractionRing.injective k[X] (RatFunc k) (by simpa using h))
    have hbp : b * p = a := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [map_mul, heq, mul_div_cancel₀ _ hb']
    obtain ⟨c, hc, hbc⟩ := hdvdA' a b ha hb ⟨p, hbp.symm⟩
    have hpc : p = c := mul_left_cancel₀ hb0 (hbp.trans hbc.symm)
    rwa [hpc]
  have hf₀E : algebraMap k[X] (RatFunc k) f₀ ∈ E :=
    IntermediateField.subset_adjoin k _ ⟨f₀, hf₀A', rfl⟩
  obtain ⟨g, hgdeg, hEg⟩ := exists_poly_generator_of_contains_nonconst E f₀ hf₀deg hf₀E
  have hg_mem_E : algebraMap k[X] (RatFunc k) g ∈ E := by
    rw [hEg]
    exact IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have hgA' : g ∈ A' := hE_inter g hg_mem_E
  have hg_ne_C : ¬ ∃ c : k, algebraMap k[X] (RatFunc k) g = RatFunc.C c := by
    rintro ⟨c, hc⟩
    have hgC : g = Polynomial.C c := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [hc, RatFunc.algebraMap_C]
    rw [hgC, Polynomial.natDegree_C] at hgdeg
    exact Nat.lt_irrefl 0 hgdeg
  have hg_trans : Transcendental k (algebraMap k[X] (RatFunc k) g) :=
    RatFunc.transcendental_of_ne_C _ hg_ne_C
  let φ : k[X] →ₐ[k] A' := Polynomial.aeval (⟨g, hgA'⟩ : A')
  have hφ_val : ∀ P : k[X], (φ P : k[X]) = Polynomial.aeval g P := fun P =>
    (Polynomial.aeval_algHom_apply A'.val (⟨g, hgA'⟩ : A') P).symm
  have hφ_inj : Function.Injective φ := by
    intro P₁ P₂ h
    have h1 : Polynomial.aeval g (P₁ - P₂) = 0 := by
      rw [map_sub, ← hφ_val, ← hφ_val, h, sub_self]
    have h2 : Polynomial.aeval (algebraMap k[X] (RatFunc k) g) (P₁ - P₂) = 0 := by
      change Polynomial.aeval (IsScalarTower.toAlgHom k k[X] (RatFunc k) g) (P₁ - P₂) = 0
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    exact sub_eq_zero.mp (transcendental_iff.mp hg_trans (P₁ - P₂) h2)
  have hφ_surj : Function.Surjective φ := by
    intro ⟨h, hh⟩
    have hhE : algebraMap k[X] (RatFunc k) h ∈
        IntermediateField.adjoin k {algebraMap k[X] (RatFunc k) g} := by
      rw [← hEg]
      exact IntermediateField.subset_adjoin k _ ⟨h, hh, rfl⟩
    let eqv := RatFunc.algEquivOfTranscendental (algebraMap k[X] (RatFunc k) g) hg_trans
    let r := eqv.symm ⟨algebraMap k[X] (RatFunc k) h, hhE⟩
    have hr : algebraMap k[X] (RatFunc k) h =
        Polynomial.aeval (algebraMap k[X] (RatFunc k) g) r.num /
          Polynomial.aeval (algebraMap k[X] (RatFunc k) g) r.denom := by
      have h1 := congrArg Subtype.val (eqv.apply_symm_apply ⟨algebraMap k[X] (RatFunc k) h, hhE⟩)
      have h2 := RatFunc.algEquivOfTranscendental_apply (algebraMap k[X] (RatFunc k) g) hg_trans r
      exact h1.symm.trans h2
    have hQ0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hQaeval : Polynomial.aeval (algebraMap k[X] (RatFunc k) g) r.denom ≠ 0 := fun h0 =>
      hQ0 (transcendental_iff.mp hg_trans r.denom h0)
    have hrel : h * Polynomial.aeval g r.denom = Polynomial.aeval g r.num := by
      apply IsFractionRing.injective k[X] (RatFunc k)
      rw [map_mul, hr]
      have hPmap : algebraMap k[X] (RatFunc k) (Polynomial.aeval g r.num) =
          Polynomial.aeval (algebraMap k[X] (RatFunc k) g) r.num :=
        (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k k[X] (RatFunc k)) g r.num).symm
      have hQmap : algebraMap k[X] (RatFunc k) (Polynomial.aeval g r.denom) =
          Polynomial.aeval (algebraMap k[X] (RatFunc k) g) r.denom :=
        (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k k[X] (RatFunc k)) g r.denom).symm
      rw [hPmap, hQmap, div_mul_cancel₀ _ hQaeval]
    obtain ⟨U, V, hUV⟩ := RatFunc.isCoprime_num_denom r
    have hunit : IsUnit (Polynomial.aeval g r.denom) := by
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.aeval g U * h + Polynomial.aeval g V, ?_⟩
      have h1 := congrArg (Polynomial.aeval g) hUV
      simp only [map_add, map_mul, map_one] at h1
      rw [← hrel] at h1
      linear_combination h1
    have hdeg0 : (Polynomial.aeval g r.denom).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hQdeg0 : r.denom.natDegree = 0 := by
      have hcomp : Polynomial.aeval g r.denom = r.denom.comp g := Polynomial.comp_eq_aeval.symm
      rw [hcomp, Polynomial.natDegree_comp] at hdeg0
      exact (Nat.mul_eq_zero.mp hdeg0).resolve_right (Nat.ne_of_gt hgdeg)
    let qc : k := r.denom.coeff 0
    have hQC : r.denom = Polynomial.C qc := Polynomial.eq_C_of_natDegree_eq_zero hQdeg0
    have hQc0 : qc ≠ 0 := by
      intro h0
      exact hQ0 (by rw [hQC, h0, map_zero])
    refine ⟨Polynomial.C qc⁻¹ * r.num, Subtype.ext ?_⟩
    rw [hφ_val, map_mul, Polynomial.aeval_C, ← hrel, hQC, Polynomial.aeval_C]
    change Polynomial.C qc⁻¹ * (h * Polynomial.C qc) = h
    rw [mul_comm h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hQc0, map_one, one_mul]
  exact ⟨hA_eq.trans ((AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm.trans e1.symm)⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_309256.main := by
  intro h1 h2 k _ _ _ n A hfin hflat
  have : Module.Finite A (MvPolynomial (Fin n) k) := hfin
  have : Module.Flat A (MvPolynomial (Fin n) k) := hflat
  have hff : Module.FaithfullyFlat A (MvPolynomial (Fin n) k) := faithfullyFlat_of_finite_flat A
  have : Module.FaithfullyFlat A (MvPolynomial (Fin n) k) := hff
  have hft : Algebra.FiniteType k A := finiteType_of_finite A
  have hnoeth : IsNoetherianRing A := isNoetherianRing_of_finite A
  have hic : IsIntegrallyClosed A := isIntegrallyClosed_of_faithfullyFlat A
  have hunits : ∀ u : Aˣ, ∃ c : k, (u : A) = algebraMap k A c := units_trivial A
  have hdim : ringKrullDim A = (n : ℕ) := ringKrullDim_subalgebra A
  match n with
  | 0 => exact ⟨0, case_zero A⟩
  | 1 => exact ⟨1, case_one A⟩
  | 2 => exact ⟨2, h1 k A hfin hflat hff hft hnoeth hic hunits hdim⟩
  | m + 3 => exact ⟨m + 3, h2 k (m + 3) (by omega) A hfin hflat hff hft hnoeth hic hunits hdim⟩

end OMA.R_mo_309256_R1
