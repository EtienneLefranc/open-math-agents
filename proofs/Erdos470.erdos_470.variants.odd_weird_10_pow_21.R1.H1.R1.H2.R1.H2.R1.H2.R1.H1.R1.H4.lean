import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.
   We show by elementary divisor-sum arithmetic that no primitive abundant number `n < 10 ^ 21`
   can have `16 ≤ n.factorization 5`. -/

namespace OMA.Erdos470HighFive

private lemma four_mul_sigma_one_five_pow_add_one (m : ℕ) :
    4 * ArithmeticFunction.sigma 1 (5 ^ m) + 1 = 5 ^ (m + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_five]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hpow : 5 ^ (k + 2) = 5 ^ (k + 1) * 5 := pow_succ 5 (k + 1)
    omega

private lemma sigma_one_lt_two_mul_of_deficient {m : ℕ} (hm : m.Deficient) :
    ArithmeticFunction.sigma 1 m < 2 * m := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  change ∑ i ∈ m.properDivisors, i < m at hm
  omega

private lemma no_primitive_abundant_five_pow_ge_16 {n : ℕ}
    (hn0 : n ≠ 0)
    (hk : 16 ≤ n.factorization 5)
    (hn_lt : n < 10 ^ 21)
    (hn_ab : n.Abundant)
    (hn_def : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  set k : ℕ := n.factorization 5
  set x : ℕ := 5 ^ (k - 1)
  set c : ℕ := ordCompl[5] n
  have hpow : 5 ^ k = 5 * x := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc
      5 ^ k = 5 ^ ((k - 1) + 1) := by rw [← hk1]
      _ = 5 ^ (k - 1) * 5 := by rw [pow_succ]
      _ = 5 * x := by rw [mul_comm]
  have hdecomp : 5 ^ k * c = n := Nat.ordProj_mul_ordCompl_eq_self n 5
  have hn_eq : 5 * x * c = n := by rw [← hpow, hdecomp]
  have hx_pos : 0 < x := Nat.pow_pos (by omega : 0 < 5)
  have hc_pos : 0 < c := Nat.ordCompl_pos 5 hn0
  have hcop5 : Nat.Coprime 5 c := Nat.coprime_ordCompl Nat.prime_five hn0
  have hcop_k : Nat.Coprime (5 ^ k) c := hcop5.pow_left k
  have hcop_k1 : Nat.Coprime x c := hcop5.pow_left (k - 1)
  have hxc_mem : x * c ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨5, ?_⟩, ?_⟩
    · calc
        n = 5 * x * c := hn_eq.symm
        _ = x * c * 5 := by ring
    · have hxc_pos : 0 < x * c := Nat.mul_pos hx_pos hc_pos
      calc
        x * c < 5 * (x * c) := by omega
        _ = 5 * x * c := by ring
        _ = n := hn_eq
  have hc_mem : c ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨5 * x, ?_⟩, ?_⟩
    · calc
        n = 5 * x * c := hn_eq.symm
        _ = c * (5 * x) := by ring
    · have h5x : 5 ≤ 5 * x := by omega
      calc
        c < 5 * c := by omega
        _ ≤ 5 * x * c := Nat.mul_le_mul_right c h5x
        _ = n := hn_eq
  set t : ℕ := ArithmeticFunction.sigma 1 x
  set u : ℕ := ArithmeticFunction.sigma 1 (5 ^ k)
  set s : ℕ := ArithmeticFunction.sigma 1 c
  have ht_eq : 4 * t + 1 = 5 * x := by
    have h := four_mul_sigma_one_five_pow_add_one (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, hpow] at h
    exact h
  have hu_eq : 4 * u + 1 = 25 * x := by
    calc
      4 * u + 1 = 5 ^ (k + 1) := four_mul_sigma_one_five_pow_add_one k
      _ = 5 ^ k * 5 := pow_succ 5 k
      _ = 5 * x * 5 := by rw [hpow]
      _ = 25 * x := by ring
  have hsigma_n : ArithmeticFunction.sigma 1 n = u * s := by
    rw [← hdecomp]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_k
  have hsigma_xc : ArithmeticFunction.sigma 1 (x * c) = t * s :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_k1
  have hab : 2 * n < u * s := by
    rw [← hsigma_n, ArithmeticFunction.sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hn_ab
  have hdef_xc : t * s < 2 * (x * c) := by
    rw [← hsigma_xc]
    exact sigma_one_lt_two_mul_of_deficient (hn_def (x * c) hxc_mem)
  have hdef_c : s < 2 * c :=
    sigma_one_lt_two_mul_of_deficient (hn_def c hc_mem)
  have h8c : 8 * c < 5 * s := by
    have hmul : 5 * x * (8 * c) < 5 * x * (5 * s) := by
      have h1 : 4 * (2 * n) < 4 * (u * s) := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < 4)
      have h2 : 4 * (u * s) + s = (4 * u + 1) * s := by ring
      have h3 : (4 * u + 1) * s = 5 * x * (5 * s) := by
        rw [hu_eq]
        ring
      have h4 : 4 * (2 * n) = 5 * x * (8 * c) := by
        rw [← hn_eq]
        ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hxs : x < s := by
    have h1 : 4 * t * s < 4 * (2 * (x * c)) := by
      calc
        4 * t * s = 4 * (t * s) := by ring
        _ < 4 * (2 * (x * c)) := Nat.mul_lt_mul_of_pos_left hdef_xc (by omega : 0 < 4)
    have h2 : 5 * x * s = 4 * t * s + s := by
      calc
        5 * x * s = (4 * t + 1) * s := by rw [ht_eq]
        _ = 4 * t * s + s := by ring
    have h3 : 8 * x * c + x ≤ 5 * x * s := by
      have h8c' : 8 * c + 1 ≤ 5 * s := h8c
      calc
        8 * x * c + x = x * (8 * c + 1) := by ring
        _ ≤ x * (5 * s) := Nat.mul_le_mul_left x h8c'
        _ = 5 * x * s := by ring
    have h4 : 4 * (2 * (x * c)) = 8 * x * c := by ring
    omega
  have hx2c : x < 2 * c := by omega
  have hbound : 5 * x * x < 2 * 10 ^ 21 := by
    calc
      5 * x * x < 5 * x * (2 * c) := Nat.mul_lt_mul_of_pos_left hx2c (by omega)
      _ = 2 * (5 * x * c) := by ring
      _ = 2 * n := by rw [hn_eq]
      _ < 2 * 10 ^ 21 := by omega
  have hx_ge : 5 ^ 15 ≤ x := Nat.pow_le_pow_right (by omega : 0 < 5) (by omega : 15 ≤ k - 1)
  have hsq_ge : 5 * 5 ^ 15 * 5 ^ 15 ≤ 5 * x * x := by
    have h1 : 5 * 5 ^ 15 ≤ 5 * x := Nat.mul_le_mul_left 5 hx_ge
    exact Nat.mul_le_mul h1 hx_ge
  have hnum : 2 * 10 ^ 21 ≤ 5 * 5 ^ 15 * 5 ^ 15 := by norm_num
  omega

end OMA.Erdos470HighFive

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro b q j _ _ hb5 hb1 hq _ _ _ n hn_lt _ hn_ab hn_def
  have hb0 : b ≠ 0 := by omega
  have hq0 : q ^ (j + 2) ≠ 0 := pow_ne_zero (j + 2) hq.ne_zero
  have hn0 : n ≠ 0 := mul_ne_zero hb0 hq0
  have h5n : 16 ≤ n.factorization 5 := by
    change 16 ≤ (b * q ^ (j + 2)).factorization 5
    rw [Nat.factorization_mul hb0 hq0, Finsupp.add_apply]
    omega
  exact False.elim
    (OMA.Erdos470HighFive.no_primitive_abundant_five_pow_ge_16 hn0 h5n hn_lt hn_ab hn_def)
