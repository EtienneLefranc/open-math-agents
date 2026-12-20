import OMAReductions.R_oeis_a384955_R1_H2_R1

-- Step oeis-a384955.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a384955.R1.H2.R1
-- Credit: @EtienneLefranc

section

open OMA.S_oeis_a384955

private theorem prod_dvd (ds : List ℕ) : (ds.map Nat.factorial).prod ∣ ds.sum.factorial := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add d ds.sum)

private theorem prod_ne (ds : List ℕ) : (ds.map Nat.factorial).prod ≠ 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [Nat.factorial_ne_zero, ih]

private theorem fact_eq (m : ℕ) :
    (Nat.digits 10 m).sum.factorial = a m * ((Nat.digits 10 m).map Nat.factorial).prod := by
  dsimp only [a]
  exact (Nat.div_mul_cancel (prod_dvd _)).symm

private theorem leg (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (p - 1) * n.factorial.factorization p + (Nat.digits p n).sum = n := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_add_cancel (Nat.digit_sum_le p n)

private theorem legList (p : ℕ) (hp : p.Prime) (ds : List ℕ) :
    (p - 1) * ((ds.map Nat.factorial).prod).factorization p
      + (ds.map fun d => (Nat.digits p d).sum).sum = ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero d) (prod_ne ds), Finsupp.add_apply, Nat.mul_add]
    have := leg p hp d
    linarith

private theorem key (p : ℕ) (hp : p.Prime) (m : ℕ) :
    (p - 1) * (a m).factorization p + (Nat.digits p (Nat.digits 10 m).sum).sum
      = ((Nat.digits 10 m).map fun d => (Nat.digits p d).sum).sum := by
  have h1 := leg p hp (Nat.digits 10 m).sum
  have h2 := legList p hp (Nat.digits 10 m)
  have ha : a m ≠ 0 := by
    intro h
    have e := fact_eq m
    rw [h, zero_mul] at e
    exact Nat.factorial_ne_zero _ e
  rw [fact_eq, Nat.factorization_mul ha (prod_ne _), Finsupp.add_apply, Nat.mul_add] at h1
  linarith

private theorem digit_ineq (d : ℕ) (hd : d < 10) :
    3 * d + 7 * (Nat.digits 5 d).sum ≤
      6 * (Nat.digits 3 d).sum + 28 * (Nat.digits 2 d).sum := by
  have h : ∀ x : Fin 10, 3 * x.val + 7 * (Nat.digits 5 x.val).sum ≤
      6 * (Nat.digits 3 x.val).sum + 28 * (Nat.digits 2 x.val).sum := by decide
  exact h ⟨d, hd⟩

private theorem list_ineq (ds : List ℕ) (h : ∀ d ∈ ds, d < 10) :
    3 * ds.sum + 7 * (ds.map fun d => (Nat.digits 5 d).sum).sum ≤
      6 * (ds.map fun d => (Nat.digits 3 d).sum).sum
        + 28 * (ds.map fun d => (Nat.digits 2 d).sum).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := digit_ineq d (h d (by simp))
    have hi := ih fun x hx => h x (by simp [hx])
    simp only [List.sum_cons, List.map_cons]
    omega

private theorem s2_linear (n : ℕ) (hn : 32 ≤ n) :
    28 * (Nat.digits 2 n).sum ≤ 2 * n + 46 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 64
    · have hfin : ∀ x : Fin 64, 32 ≤ x.val → 28 * (Nat.digits 2 x.val).sum ≤ 2 * x.val + 46 := by
        decide
      exact hfin ⟨n, hlt⟩ hn
    · have hq : 32 ≤ n / 2 := by omega
      have hsub := ih (n / 2) (by omega) hq
      have hd : Nat.digits 2 n = n % 2 :: Nat.digits 2 (n / 2) :=
        Nat.digits_eq_cons_digits_div (by decide) (by omega)
      rw [hd, List.sum_cons]
      omega

private theorem s3_linear (n : ℕ) :
    6 * (Nat.digits 3 n).sum ≤ n + 16 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 15
    · have hfin : ∀ x : Fin 15, 6 * (Nat.digits 3 x.val).sum ≤ x.val + 16 := by decide
      exact hfin ⟨n, hlt⟩
    · have hsub := ih (n / 3) (by omega)
      have hd : Nat.digits 3 n = n % 3 :: Nat.digits 3 (n / 3) :=
        Nat.digits_eq_cons_digits_div (by decide) (by omega)
      rw [hd, List.sum_cons]
      omega

private theorem no_small_S (S : ℕ) (hS : 25 ≤ S) :
    6 * (Nat.digits 3 S).sum + 28 * (Nat.digits 2 S).sum < 3 * S + 68 := by
  by_cases hlt : S < 32
  · have hfin : ∀ x : Fin 32, 25 ≤ x.val →
        6 * (Nat.digits 3 x.val).sum + 28 * (Nat.digits 2 x.val).sum < 3 * x.val + 68 := by
      decide
    exact hfin ⟨S, hlt⟩ hS
  · have h2 := s2_linear S (by omega)
    have h3 := s3_linear S
    omega

theorem OMA.solution : OMA.R_oeis_a384955_R1_H2_R1.H1 := by
  intro m hm h5 h2 hS h9 heq
  set S := (Nat.digits 10 m).sum with hSdef
  have hm10 : m % 10 = 5 := by
    have h5r : m % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
    have h2r : m % 2 ≠ 0 := fun h => h2 (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hdigits : Nat.digits 10 m = 5 :: Nat.digits 10 (m / 10) := by
    rw [Nat.digits_eq_cons_digits_div (by decide) hm.ne', hm10]
  have htail := list_ineq (Nat.digits 10 (m / 10))
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  have hfive : 3 * 5 + 7 * (Nat.digits 5 5).sum + 52 =
      6 * (Nat.digits 3 5).sum + 28 * (Nat.digits 2 5).sum := by decide
  have hsum : 3 * S + 7 * ((Nat.digits 10 m).map fun d => (Nat.digits 5 d).sum).sum + 52 ≤
      6 * ((Nat.digits 10 m).map fun d => (Nat.digits 3 d).sum).sum
        + 28 * ((Nat.digits 10 m).map fun d => (Nat.digits 2 d).sum).sum := by
    rw [hSdef, hdigits]
    simp only [List.sum_cons, List.map_cons]
    omega
  have k2 := key 2 Nat.prime_two m
  have k3 := key 3 Nat.prime_three m
  have k5 := key 5 (by decide : Nat.Prime 5) m
  have h10_3 : (10 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (10 : ℕ))
  have h10_5 : (10 : ℕ).factorization 5 = 1 := by
    rw [show (10 : ℕ) = 2 * 5 by decide,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)]
    have hp5 : Nat.Prime 5 := by decide
    simp [Nat.prime_two.factorization, hp5.factorization]
  have hv3 : (a m).factorization 3 ≤ 1 := by
    have hfac : (a m).factorization 3 = m.factorization 3 := by
      conv_lhs => rw [heq]
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (10 : ℕ) ≠ 0)) hm.ne',
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h10_3]
      omega
    rw [hfac]
    by_contra hgt
    have h9m : 3 ^ 2 ∣ m :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
    exact h9 ((Nat.nine_dvd_iff m).mp h9m)
  have hv5 : (a m).factorization 2 + 1 ≤ (a m).factorization 5 := by
    have hp5 : Nat.Prime 5 := by decide
    have hm5 : 0 < m.factorization 5 := hp5.factorization_pos_of_dvd hm.ne' h5
    have hfac : (a m).factorization 5 = (a m).factorization 2 + m.factorization 5 := by
      conv_lhs => rw [heq]
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (10 : ℕ) ≠ 0)) hm.ne',
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, h10_5]
      omega
    omega
  have hcontra := no_small_S S hS
  rw [← hSdef] at k2 k3 k5
  omega

end
