import OMAReductions.R_oeis_a143106_R1

-- Step oeis-a143106.R1.H2: hypothesis H2 of reduction oeis-a143106.R1
-- Credit: @EtienneLefranc

/-!
# Proof of `oeis-a143106.R1.H2`: No two-branch mixing for DKR-union extremal polynomials

For an extremal polynomial `p(x, y)` of odd degree `2k + 1` supported inside the union of the two
D'Angelo-Kos-Riehl branches `A_k ∪ B_k`, substituting `(x, y) = (1/(1+z), z/(1+z))` and clearing
`(1 + z)^(2k + 1)` turns `p(t, 1 - t) = 1` into `F(z) + z^(2k+1) G(1/z) = R(z)`, where
`F, G, R` are polynomials in `w = z(1 + z)` and `R(z) = (1 + z)^(2k+1) - 1 - z^(2k+1)`.

1. Applying the order-3 anharmonic orbit `z ↦ -1 - 1/z ↦ -1/(1 + z) ↦ z` to `S = F + G - R`
   gives `S(z) = -S(z)`, hence `S = 0` and `cA(j) + cB(j) = α_j > 0` for all `1 ≤ j ≤ k`.
2. By the pigeonhole principle on the `k` interior support monomials (indexed by total degree
   `2k + 1 - j`), each level `j` uses exactly one branch with exact coefficient `α_j`.
3. Thus both branch polynomials satisfy `z^(2k+1) P(1/z) = P(z)`. Removing the symmetric
   shared monomial (if `3 ∣ 2k + 1`) and taking the branch avoiding `j = 1`, any nonempty
   index set `T` forces `2 ≤ a = min T < max T = b` with `a + 2b = 2k + 1` and `α_a = α_b`,
   contradicting the strict descending-factorial inequality `α_b < α_a`.
-/

namespace OMA.A143106H2

open Finset MvPolynomial Polynomial OMA.S_oeis_a143106
open scoped BigOperators

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b

private lemma mon_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

private lemma mon_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private lemma mon_eq_iff {a₁ b₁ a₂ b₂ : ℕ} :
    mon a₁ b₁ = mon a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa [mon_zero] using congrArg (fun f => f 0) h,
      by simpa [mon_one] using congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma finsupp_eq_mon (m : Fin 2 →₀ ℕ) : m = mon (m 0) (m 1) := by
  ext i
  fin_cases i <;> simp [mon]

private noncomputable def aMon (k j : ℕ) : Fin 2 →₀ ℕ :=
  mon (2 * k + 1 - 2 * j) j

private noncomputable def bMon (k j : ℕ) : Fin 2 →₀ ℕ :=
  mon j (2 * k + 1 - 2 * j)

private def lucasCoeff (n j : ℕ) : ℕ :=
  if j = 0 then (if n = 0 then 2 else 1)
  else if 2 * j ≤ n then Nat.choose (n - j) j + Nat.choose (n - 1 - j) (j - 1)
  else 0

private lemma lucasCoeff_zero_left (j : ℕ) :
    lucasCoeff 0 j = if j = 0 then 2 else 0 := by
  by_cases hj : j = 0
  · simp [lucasCoeff, hj]
  · unfold lucasCoeff
    rw [if_neg hj, if_neg (by omega), if_neg hj]

private lemma lucasCoeff_one_left (j : ℕ) :
    lucasCoeff 1 j = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [lucasCoeff, hj]
  · unfold lucasCoeff
    rw [if_neg hj, if_neg (by omega), if_neg hj]

private lemma lucasCoeff_pos {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    0 < lucasCoeff (2 * k + 1) j := by
  unfold lucasCoeff
  have hj0 : j ≠ 0 := by omega
  have h2j : 2 * j ≤ 2 * k + 1 := by omega
  rw [if_neg hj0, if_pos h2j]
  have hle : j ≤ 2 * k + 1 - j := by omega
  have hc : 0 < Nat.choose (2 * k + 1 - j) j := Nat.choose_pos hle
  omega

private lemma lucasCoeff_recurrence (n j : ℕ) :
    lucasCoeff (n + 2) j =
      lucasCoeff (n + 1) j + if j = 0 then 0 else lucasCoeff n (j - 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    simp [lucasCoeff]
  · rw [if_neg hj0]
    by_cases hj1 : j = 1
    · subst hj1
      cases n with
      | zero => simp [lucasCoeff]
      | succ m =>
        unfold lucasCoeff
        simp only [one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, and_false,
          Nat.sub_self, Nat.choose_zero_right]
        rw [if_pos (by omega), if_pos (by omega)]
        have hm1 : m + 1 + 2 - 1 = m + 2 := by omega
        have hm2 : m + 1 + 1 - 1 = m + 1 := by omega
        rw [hm1, hm2]
        simp [Nat.choose_one_right]
    · have hj2 : 2 ≤ j := by omega
      have hjm1 : j - 1 ≠ 0 := by omega
      by_cases hgt : n + 2 < 2 * j
      · unfold lucasCoeff
        rw [if_neg hj0, if_neg (by omega), if_neg hj0, if_neg (by omega),
          if_neg hjm1, if_neg (by omega)]
      · by_cases heq : 2 * j = n + 2
        · unfold lucasCoeff
          rw [if_neg hj0, if_pos (by omega), if_neg hj0, if_neg (by omega),
            if_neg hjm1, if_pos (by omega)]
          have e1 : n + 2 - j = j := by omega
          have e2 : n + 2 - 1 - j = j - 1 := by omega
          have e3 : n - (j - 1) = j - 1 := by omega
          have e4 : n - 1 - (j - 1) = j - 2 := by omega
          have e5 : j - 1 - 1 = j - 2 := by omega
          rw [e1, e2, e3, e4, e5, Nat.choose_self, Nat.choose_self, Nat.choose_self]
        · by_cases heq1 : 2 * j = n + 1
          · unfold lucasCoeff
            rw [if_neg hj0, if_pos (by omega), if_neg hj0, if_pos (by omega),
              if_neg hjm1, if_pos (by omega)]
            have e1 : n + 2 - j = j + 1 := by omega
            have e2 : n + 2 - 1 - j = j := by omega
            have e3 : n + 1 - j = j := by omega
            have e4 : n + 1 - 1 - j = j - 1 := by omega
            have e5 : n - (j - 1) = j := by omega
            have e6 : n - 1 - (j - 1) = j - 1 := by omega
            have e7 : j - 1 - 1 = j - 2 := by omega
            rw [e1, e2, e3, e4, e5, e6, e7, Nat.choose_self, Nat.choose_self]
            have h1 : Nat.choose (j + 1) j = j + 1 := by
              rw [Nat.choose_symm_add]
              simp
            have h2 : Nat.choose j (j - 1) = j := by
              rw [Nat.choose_symm (by omega), Nat.choose_one_right]
            have h3 : Nat.choose (j - 1) (j - 2) = j - 1 := by
              rw [show j - 2 = (j - 1) - 1 by omega, Nat.choose_symm (by omega),
                Nat.choose_one_right]
            rw [h1, h2, h3]
            omega
          · have h2j : 2 * j ≤ n := by omega
            unfold lucasCoeff
            rw [if_neg hj0, if_pos (by omega), if_neg hj0, if_pos (by omega),
              if_neg hjm1, if_pos (by omega)]
            have e1 : n + 2 - j = (n + 1 - j) + 1 := by omega
            have e2 : n + 2 - 1 - j = (n - j) + 1 := by omega
            have e3 : n + 1 - 1 - j = n - j := by omega
            have e4 : n - (j - 1) = n + 1 - j := by omega
            have e5 : n - 1 - (j - 1) = n - j := by omega
            have ej : j = (j - 1) + 1 := by omega
            have ejm : j - 1 = (j - 2) + 1 := by omega
            have ejmm : j - 1 - 1 = j - 2 := by omega
            rw [e1, e2, e3, e4, e5, ejmm]
            have hp1 : Nat.choose ((n + 1 - j) + 1) j =
                Nat.choose (n + 1 - j) (j - 1) + Nat.choose (n + 1 - j) j := by
              conv_lhs => rw [ej]
              rw [Nat.choose_succ_succ', ← ej]
            have hp2 : Nat.choose ((n - j) + 1) (j - 1) =
                Nat.choose (n - j) (j - 2) + Nat.choose (n - j) (j - 1) := by
              conv_lhs => rw [ejm]
              rw [Nat.choose_succ_succ', ← ejm]
            rw [hp1, hp2]
            omega

private lemma lucasCoeff_eq_zero_of_lt {n j : ℕ} (h : n < 2 * j) :
    lucasCoeff n j = 0 := by
  unfold lucasCoeff
  have hj0 : j ≠ 0 := by omega
  rw [if_neg hj0, if_neg (by omega)]

private lemma sum_lucasCoeff_mul (n : ℕ) (z : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (lucasCoeff n j : ℝ) * (z * (1 + z)) ^ j =
      (1 + z) ^ n + (-z) ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp [lucasCoeff_zero_left]
      ring
    | 1 =>
      simp [lucasCoeff_one_left]
    | m + 2 =>
      have ihm1 := ih (m + 1) (by omega)
      have ihm0 := ih m (by omega)
      have hstep : (1 + z) ^ (m + 2) + (-z) ^ (m + 2) =
          ((1 + z) ^ (m + 1) + (-z) ^ (m + 1)) +
          (z * (1 + z)) * ((1 + z) ^ m + (-z) ^ m) := by ring
      rw [hstep, ← ihm1, ← ihm0]
      have hsplit :
          ∑ j ∈ Finset.range (m + 3), (lucasCoeff (m + 2) j : ℝ) * (z * (1 + z)) ^ j =
            (∑ j ∈ Finset.range (m + 3), (lucasCoeff (m + 1) j : ℝ) * (z * (1 + z)) ^ j) +
            (∑ j ∈ Finset.range (m + 3),
              ((if j = 0 then (0 : ℕ) else lucasCoeff m (j - 1)) : ℝ) * (z * (1 + z)) ^ j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lucasCoeff_recurrence m j]
        push_cast
        ring
      rw [hsplit]
      congr 1
      · rw [Finset.sum_range_succ]
        have hzero : lucasCoeff (m + 1) (m + 2) = 0 := lucasCoeff_eq_zero_of_lt (by omega)
        simp [hzero]
      · rw [Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ]
        have hzero : lucasCoeff m (m + 1) = 0 := lucasCoeff_eq_zero_of_lt (by omega)
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hzero, Nat.cast_zero,
          zero_mul, add_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring

private lemma sum_alpha_eq (k : ℕ) (z : ℝ) :
    ∑ j ∈ Finset.Icc 1 k, (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j =
      (1 + z) ^ (2 * k + 1) - 1 - z ^ (2 * k + 1) := by
  have h := sum_lucasCoeff_mul (2 * k + 1) z
  have hneg : (-z) ^ (2 * k + 1) = - z ^ (2 * k + 1) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, pow_succ]
    ring
  rw [hneg] at h
  have hcut :
      ∑ j ∈ Finset.range (2 * k + 2), (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j =
        ∑ j ∈ Finset.range (k + 1), (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn => ?_
    rw [Finset.mem_range] at hj hjn
    have h0 : lucasCoeff (2 * k + 1) j = 0 := lucasCoeff_eq_zero_of_lt (by omega)
    simp [h0]
  rw [hcut, Finset.sum_range_succ'] at h
  have h0 : lucasCoeff (2 * k + 1) 0 = 1 := by simp [lucasCoeff]
  rw [h0] at h
  simp only [pow_zero, Nat.cast_one, mul_one] at h
  have hshift :
      ∑ j ∈ Finset.range k, (lucasCoeff (2 * k + 1) (j + 1) : ℝ) * (z * (1 + z)) ^ (j + 1) =
        ∑ j ∈ Finset.Icc 1 k, (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j := by
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro j _
      rfl
  rw [hshift] at h
  linarith

private lemma mul_lucasCoeff {n j : ℕ} (hj1 : 1 ≤ j) (h2j : 2 * j ≤ n) :
    j * lucasCoeff n j = n * Nat.choose (n - 1 - j) (j - 1) := by
  unfold lucasCoeff
  rw [if_neg (by omega), if_pos h2j]
  have hmul : (n - j) * Nat.choose (n - 1 - j) (j - 1) = Nat.choose (n - j) j * j := by
    have h := Nat.add_one_mul_choose_eq (n - 1 - j) (j - 1)
    have e1 : n - 1 - j + 1 = n - j := by omega
    have e2 : j - 1 + 1 = j := by omega
    rwa [e1, e2] at h
  have hsplit : n = (n - j) + j := by omega
  calc
    j * (Nat.choose (n - j) j + Nat.choose (n - 1 - j) (j - 1))
        = Nat.choose (n - j) j * j + j * Nat.choose (n - 1 - j) (j - 1) := by ring
    _ = (n - j) * Nat.choose (n - 1 - j) (j - 1) + j * Nat.choose (n - 1 - j) (j - 1) := by
          rw [← hmul]
    _ = ((n - j) + j) * Nat.choose (n - 1 - j) (j - 1) := by ring
    _ = n * Nat.choose (n - 1 - j) (j - 1) := by rw [← hsplit]

private lemma descFactorial_mul_factorial {m r : ℕ} (h : r ≤ m) :
    m.descFactorial r * (m - r).factorial = m.factorial := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    have hr : r ≤ m := by omega
    have hpos : m - r = (m - (r + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc
      (m - r) * m.descFactorial r * (m - (r + 1)).factorial
          = m.descFactorial r * ((m - r) * (m - (r + 1)).factorial) := by ring
      _ = m.descFactorial r * (m - r).factorial := by
            conv_rhs => rw [hpos, Nat.factorial_succ]
            rw [← hpos]
      _ = m.factorial := ih hr

private lemma descFactorial_strictMono_left {r x y : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) (hxy : x < y) :
    x.descFactorial r < y.descFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simpa only [Nat.zero_add, Nat.descFactorial_one] using hxy
    | succ r' =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      have h1 : x - (r' + 1) < y - (r' + 1) := by omega
      have h2 : x.descFactorial (r' + 1) < y.descFactorial (r' + 1) :=
        ih (by omega) (by omega)
      have hpos : 0 < x.descFactorial (r' + 1) :=
        Nat.descFactorial_pos.mpr (by omega)
      calc
        (x - (r' + 1)) * x.descFactorial (r' + 1)
            < (y - (r' + 1)) * x.descFactorial (r' + 1) := Nat.mul_lt_mul_of_pos_right h1 hpos
        _ < (y - (r' + 1)) * y.descFactorial (r' + 1) := Nat.mul_lt_mul_of_pos_left h2 (by omega)

private lemma lucasCoeff_lt_of_sum_eq {k a b : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hsum : a + 2 * b = 2 * k + 1) :
    lucasCoeff (2 * k + 1) b < lucasCoeff (2 * k + 1) a := by
  set n := 2 * k + 1 with hn_def
  have hn_pos : 0 < n := by omega
  have h1 : a * lucasCoeff n a = n * Nat.choose (2 * b - 1) (a - 1) := by
    have hm := mul_lucasCoeff (n := n) (j := a) (by omega) (by omega)
    have heq : n - 1 - a = 2 * b - 1 := by omega
    rwa [heq] at hm
  have h2 : b * lucasCoeff n b = n * Nat.choose (a + b - 1) (b - 1) := by
    have hm := mul_lucasCoeff (n := n) (j := b) (by omega) (by omega)
    have heq : n - 1 - b = a + b - 1 := by omega
    rwa [heq] at hm
  have ha_fac : a.factorial = a * (a - 1).factorial := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hb_fac : b.factorial = b * (b - 1).factorial := by
    have : b = (b - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.factorial_succ]
    rw [← this]
  have hLHS : a.factorial * lucasCoeff n a = n * (2 * b - 1).descFactorial (a - 1) := by
    rw [ha_fac, mul_comm a (a - 1).factorial, mul_assoc, h1]
    rw [← mul_assoc, mul_comm (a - 1).factorial n, mul_assoc]
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hRHS_mul : a.factorial * b.factorial * lucasCoeff n b =
      n * (a + b - 1).descFactorial (a - 1) * b.factorial := by
    have hch : Nat.choose (a + b - 1) (b - 1) * (b - 1).factorial * a.factorial =
        (a + b - 1).factorial := by
      have hsub : a + b - 1 - (b - 1) = a := by omega
      have := Nat.choose_mul_factorial_mul_factorial (n := a + b - 1) (k := b - 1) (by omega)
      rwa [hsub] at this
    have hdf : (a + b - 1).descFactorial (a - 1) * b.factorial = (a + b - 1).factorial := by
      have hsub : a + b - 1 - (a - 1) = b := by omega
      have := descFactorial_mul_factorial (m := a + b - 1) (r := a - 1) (by omega)
      rwa [hsub] at this
    calc
      a.factorial * b.factorial * lucasCoeff n b
          = a.factorial * (b - 1).factorial * (b * lucasCoeff n b) := by
              rw [hb_fac]; ring
      _ = a.factorial * (b - 1).factorial * (n * Nat.choose (a + b - 1) (b - 1)) := by
            rw [h2]
      _ = n * (Nat.choose (a + b - 1) (b - 1) * (b - 1).factorial * a.factorial) := by ring
      _ = n * (a + b - 1).factorial := by rw [hch]
      _ = n * ((a + b - 1).descFactorial (a - 1) * b.factorial) := by rw [← hdf]
      _ = n * (a + b - 1).descFactorial (a - 1) * b.factorial := by ring
  have hRHS : a.factorial * lucasCoeff n b = n * (a + b - 1).descFactorial (a - 1) := by
    have hmul : (a.factorial * lucasCoeff n b) * b.factorial =
        (n * (a + b - 1).descFactorial (a - 1)) * b.factorial := by
      calc
        (a.factorial * lucasCoeff n b) * b.factorial
            = a.factorial * b.factorial * lucasCoeff n b := by ring
        _ = n * (a + b - 1).descFactorial (a - 1) * b.factorial := hRHS_mul
    exact Nat.mul_right_cancel (Nat.factorial_pos b) hmul
  have hlt_df : (a + b - 1).descFactorial (a - 1) < (2 * b - 1).descFactorial (a - 1) :=
    descFactorial_strictMono_left (by omega) (by omega) (by omega)
  have hlt_mul : a.factorial * lucasCoeff n b < a.factorial * lucasCoeff n a := by
    rw [hLHS, hRHS]
    exact Nat.mul_lt_mul_of_pos_left hlt_df hn_pos
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

private lemma poly_eq_of_eval_ne {P Q : Polynomial ℝ}
    (h : ∀ z : ℝ, z ≠ 0 → z ≠ -1 → P.eval z = Q.eval z) : P = Q := by
  by_contra hne
  have hD : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hfin : ({z : ℝ | (P - Q).eval z = 0}).Finite := by
    refine (P - Q).roots.toFinset.finite_toSet.subset ?_
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD, Polynomial.IsRoot]
    exact hz
  have hinf : ({z : ℝ | z ≠ 0 ∧ z ≠ -1} : Set ℝ).Infinite := by
    have h1 : ({z : ℝ | z ≠ 0 ∧ z ≠ -1} : Set ℝ) = Set.univ \ ({0, -1} : Set ℝ) := by
      ext z
      simp [not_or]
    rw [h1]
    exact Set.infinite_univ.sdiff (Set.toFinite _)
  exact hinf (hfin.subset fun z ⟨hz0, hz1⟩ => by
    change (P - Q).eval z = 0
    rw [Polynomial.eval_sub, h z hz0 hz1, sub_self])

private noncomputable def W : Polynomial ℝ := Polynomial.X * (1 + Polynomial.X)

private lemma W_eq : W = Polynomial.X ^ 2 + Polynomial.X := by
  unfold W
  ring

private lemma W_natDegree : W.natDegree = 2 := by
  rw [W_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

private lemma W_monic : W.Monic := by
  rw [W_eq]
  refine (Polynomial.monic_X_pow 2).add_of_left ?_
  rw [Polynomial.degree_X, Polynomial.degree_X_pow]
  norm_cast

private lemma W_pow_eval_inv_shift (j : ℕ) (z : ℝ) :
    (W ^ j).eval (-1 - z) = (W ^ j).eval z := by
  simp only [W, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X]
  congr 1
  ring

private lemma sum_W_eq_zero_imp {k : ℕ} {d : ℕ → ℝ}
    (h : ∑ j ∈ Finset.Icc 1 k, Polynomial.C (d j) * W ^ j = 0) :
    ∀ j ∈ Finset.Icc 1 k, d j = 0 := by
  by_contra hne
  push Not at hne
  let T := (Finset.Icc 1 k).filter (fun j => d j ≠ 0)
  have hT : T.Nonempty := by
    obtain ⟨j, hj, hdj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hdj⟩⟩
  let m := T.max' hT
  have hmT : m ∈ T := Finset.max'_mem T hT
  have hdm : d m ≠ 0 := (Finset.mem_filter.mp hmT).2
  have hmI : m ∈ Finset.Icc 1 k := (Finset.mem_filter.mp hmT).1
  have hcoeff0 : (∑ j ∈ Finset.Icc 1 k, Polynomial.C (d j) * W ^ j).coeff (2 * m) = 0 := by
    rw [h, Polynomial.coeff_zero]
  rw [Polynomial.finsetSum_coeff] at hcoeff0
  have hsingle :
      ∑ j ∈ Finset.Icc 1 k, (Polynomial.C (d j) * W ^ j).coeff (2 * m) =
        (Polynomial.C (d m) * W ^ m).coeff (2 * m) := by
    refine Finset.sum_eq_single m ?_ (fun hm' => absurd hmI hm')
    intro j hj hjm
    by_cases hdj : d j = 0
    · simp [hdj]
    · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, hdj⟩
      have hjle : j ≤ m := Finset.le_max' T j hjT
      have hjlt : j < m := lt_of_le_of_ne hjle hjm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg1 : (Polynomial.C (d j) * W ^ j).natDegree ≤ (W ^ j).natDegree :=
        Polynomial.natDegree_C_mul_le (d j) (W ^ j)
      have hdeg2 : (W ^ j).natDegree = 2 * j := by
        rw [W_monic.natDegree_pow, W_natDegree]
        ring
      omega
  rw [hsingle, Polynomial.coeff_C_mul] at hcoeff0
  have hlead : (W ^ m).coeff (2 * m) = 1 := by
    have hdeg : (W ^ m).natDegree = 2 * m := by
      rw [W_monic.natDegree_pow, W_natDegree]
      ring
    rw [← hdeg]
    exact (W_monic.pow m).leadingCoeff
  rw [hlead, mul_one] at hcoeff0
  exact hdm hcoeff0

private lemma coeff_X_pow_mul_one_add_X_pow_lt {m j r : ℕ} (h : r < m) :
    (Polynomial.X ^ m * (1 + Polynomial.X : Polynomial ℝ) ^ j).coeff r = 0 := by
  rw [Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr h]

private lemma coeff_X_pow_mul_one_add_X_pow_eq (m j : ℕ) :
    (Polynomial.X ^ m * (1 + Polynomial.X : Polynomial ℝ) ^ j).coeff m = 1 := by
  have h := Polynomial.coeff_X_pow_mul ((1 + Polynomial.X : Polynomial ℝ) ^ j) m 0
  rw [zero_add] at h
  rw [h, Polynomial.coeff_zero_eq_eval_zero]
  simp

private lemma self_recip_subset_empty {k : ℕ} {T : Finset ℕ}
    (hTsub : T ⊆ Finset.Icc 1 k)
    (h1 : 1 ∉ T)
    (h3 : ∀ j ∈ T, 3 * j ≠ 2 * k + 1)
    (heq : ∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j =
      ∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j) :
    T = ∅ := by
  by_contra hne
  have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let a := T.min' hTne
  let b := T.max' hTne
  have haT : a ∈ T := Finset.min'_mem T hTne
  have hbT : b ∈ T := Finset.max'_mem T hTne
  have haI : a ∈ Finset.Icc 1 k := hTsub haT
  have hbI : b ∈ Finset.Icc 1 k := hTsub hbT
  rw [Finset.mem_Icc] at haI hbI
  have ha2 : 2 ≤ a := by
    have : a ≠ 1 := fun h => h1 (h ▸ haT)
    omega
  have hab_le : a ≤ b := Finset.min'_le T b hbT
  have hL_lt : ∀ r < a, (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j).coeff r = 0 := by
    intro r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have haj : a ≤ j := Finset.min'_le T j hj
    rw [Polynomial.coeff_C_mul, W, mul_pow, coeff_X_pow_mul_one_add_X_pow_lt (by omega), mul_zero]
  have hL_a : (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j).coeff a =
      (lucasCoeff (2 * k + 1) a : ℝ) := by
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single a]
    · rw [Polynomial.coeff_C_mul, W, mul_pow, coeff_X_pow_mul_one_add_X_pow_eq, mul_one]
    · intro j hj hja
      have haj : a < j := lt_of_le_of_ne (Finset.min'_le T j hj) (Ne.symm hja)
      rw [Polynomial.coeff_C_mul, W, mul_pow, coeff_X_pow_mul_one_add_X_pow_lt haj, mul_zero]
    · intro ha'; exact absurd haT ha'
  set m := 2 * k + 1 - 2 * b with hm_def
  have hR_lt : ∀ r < m,
      (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j).coeff r = 0 := by
    intro r hr
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjb : j ≤ b := Finset.le_max' T j hj
    rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_one_add_X_pow_lt (by omega), mul_zero]
  have hR_m :
      (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j).coeff m =
      (lucasCoeff (2 * k + 1) b : ℝ) := by
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single b]
    · rw [mul_assoc, Polynomial.coeff_C_mul, ← hm_def, coeff_X_pow_mul_one_add_X_pow_eq, mul_one]
    · intro j hj hjb
      have hjlt : j < b := lt_of_le_of_ne (Finset.le_max' T j hj) hjb
      rw [mul_assoc, Polynomial.coeff_C_mul, coeff_X_pow_mul_one_add_X_pow_lt (by omega), mul_zero]
    · intro hb'; exact absurd hbT hb'
  have ha_pos : (0 : ℝ) < (lucasCoeff (2 * k + 1) a : ℝ) :=
    Nat.cast_pos.mpr (lucasCoeff_pos haI.1 haI.2)
  have hb_pos : (0 : ℝ) < (lucasCoeff (2 * k + 1) b : ℝ) :=
    Nat.cast_pos.mpr (lucasCoeff_pos hbI.1 hbI.2)
  have ham : a = m := by
    by_contra hne_am
    rcases lt_or_gt_of_ne hne_am with hlt | hgt
    · have h1' := congrArg (fun P : Polynomial ℝ => P.coeff a) heq
      rw [hL_a, hR_lt a hlt] at h1'
      linarith
    · have h1' := congrArg (fun P : Polynomial ℝ => P.coeff m) heq
      rw [hL_lt m hgt, hR_m] at h1'
      linarith
  have hsum : a + 2 * b = 2 * k + 1 := by omega
  have hab : a < b := by
    have h3a := h3 a haT
    omega
  have hcoeff_eq : (lucasCoeff (2 * k + 1) a : ℝ) = (lucasCoeff (2 * k + 1) b : ℝ) := by
    have h1' := congrArg (fun P : Polynomial ℝ => P.coeff a) heq
    calc
      (lucasCoeff (2 * k + 1) a : ℝ)
          = (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j).coeff a := hL_a.symm
      _ = (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
            Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j).coeff a := h1'
      _ = (∑ j ∈ T, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
            Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j).coeff m := by rw [ham]
      _ = (lucasCoeff (2 * k + 1) b : ℝ) := hR_m
  have hnat_eq : lucasCoeff (2 * k + 1) a = lucasCoeff (2 * k + 1) b := by
    exact_mod_cast hcoeff_eq
  have hlt := lucasCoeff_lt_of_sum_eq ha2 hab hsum
  omega

private lemma eval_at_t_eq (p : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    MvPolynomial.eval ![t, 1 - t] p =
      ∑ m ∈ p.support, p.coeff m * (t ^ (m 0) * (1 - t) ^ (m 1)) := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_two]
  simp

private lemma h2_of_ge_two {k : ℕ} (hk : 2 ≤ k) (p : MvPolynomial (Fin 2) ℝ)
    (hp : Extremal (2 * k + 1) p)
    (hsupp : ∀ m ∈ p.support,
      (m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
      (2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0))) :
    (∀ m ∈ p.support, m 0 + 2 * m 1 = 2 * k + 1 ∨ (m 0 = 0 ∧ m 1 = 2 * k + 1)) ∨
    (∀ m ∈ p.support, 2 * m 0 + m 1 = 2 * k + 1 ∨ (m 0 = 2 * k + 1 ∧ m 1 = 0)) := by
  obtain ⟨hpos, _hdeg, hcard, heval⟩ := hp
  have hcard' : p.support.card = k + 2 := by omega
  let e0 := mon 0 (2 * k + 1)
  let e1 := mon (2 * k + 1) 0
  have he0_ne_e1 : e0 ≠ e1 := by
    intro h
    have := (mon_eq_iff.mp h).1
    omega
  have hc_e0 : p.coeff e0 = 1 := by
    have h0 := heval 0
    rw [eval_at_t_eq] at h0
    have hsum : ∑ m ∈ p.support, p.coeff m * (0 ^ m 0 * (1 - 0 : ℝ) ^ m 1) = p.coeff e0 := by
      by_cases he0m : e0 ∈ p.support
      · rw [Finset.sum_eq_single e0]
        · simp [e0, mon_zero, mon_one]
        · intro m hm hme0
          have hm0 : m 0 ≠ 0 := by
            intro hz
            have hs := hsupp m hm
            have hm1 : m 1 = 2 * k + 1 := by omega
            apply hme0
            rw [finsupp_eq_mon m, hz, hm1]
          simp [zero_pow hm0]
        · intro h; exact absurd he0m h
      · have hcz : p.coeff e0 = 0 := MvPolynomial.notMem_support_iff.mp he0m
        rw [hcz]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm0 : m 0 ≠ 0 := by
          intro hz
          have hs := hsupp m hm
          have hm1 : m 1 = 2 * k + 1 := by omega
          apply he0m
          have hmeq : m = e0 := by rw [finsupp_eq_mon m, hz, hm1]
          exact hmeq ▸ hm
        simp [zero_pow hm0]
    linarith
  have hc_e1 : p.coeff e1 = 1 := by
    have h1 := heval 1
    rw [eval_at_t_eq] at h1
    have hsum : ∑ m ∈ p.support, p.coeff m * (1 ^ m 0 * (1 - 1 : ℝ) ^ m 1) = p.coeff e1 := by
      by_cases he1m : e1 ∈ p.support
      · rw [Finset.sum_eq_single e1]
        · simp [e1, mon_zero, mon_one]
        · intro m hm hme1
          have hm1 : m 1 ≠ 0 := by
            intro hz
            have hs := hsupp m hm
            have hm0 : m 0 = 2 * k + 1 := by omega
            apply hme1
            rw [finsupp_eq_mon m, hm0, hz]
          simp [sub_self, zero_pow hm1]
        · intro h; exact absurd he1m h
      · have hcz : p.coeff e1 = 0 := MvPolynomial.notMem_support_iff.mp he1m
        rw [hcz]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm1 : m 1 ≠ 0 := by
          intro hz
          have hs := hsupp m hm
          have hm0 : m 0 = 2 * k + 1 := by omega
          apply he1m
          have hmeq : m = e1 := by rw [finsupp_eq_mon m, hm0, hz]
          exact hmeq ▸ hm
        simp [sub_self, zero_pow hm1]
    linarith
  have he0_mem : e0 ∈ p.support := MvPolynomial.mem_support_iff.mpr (by linarith)
  have he1_mem : e1 ∈ p.support := MvPolynomial.mem_support_iff.mpr (by linarith)
  let S₀ := (p.support.erase e0).erase e1
  have he1_in_erase : e1 ∈ p.support.erase e0 := Finset.mem_erase.mpr ⟨he0_ne_e1.symm, he1_mem⟩
  have hS0_card : S₀.card = k := by
    dsimp only [S₀]
    rw [Finset.card_erase_of_mem he1_in_erase, Finset.card_erase_of_mem he0_mem]
    omega
  let cA : ℕ → ℝ := fun j => p.coeff (aMon k j)
  let cB : ℕ → ℝ := fun j => if 3 * j = 2 * k + 1 then 0 else p.coeff (bMon k j)
  let UA := (Finset.Icc 1 k).image (aMon k)
  let UB := ((Finset.Icc 1 k).filter (fun j => 3 * j ≠ 2 * k + 1)).image (bMon k)
  have hDisj : Disjoint UA UB := by
    rw [Finset.disjoint_left]
    intro m hmA hmB
    rcases Finset.mem_image.mp hmA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hmB with ⟨j, hj, heq⟩
    rw [Finset.mem_Icc] at hi
    obtain ⟨hjI, hj3⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_Icc] at hjI
    have hpair := mon_eq_iff.mp heq
    omega
  have hS0_sub : S₀ ⊆ UA ∪ UB := by
    intro m hm
    have hm_ne1 : m ≠ e1 := (Finset.mem_erase.mp hm).1
    have hm' := (Finset.mem_erase.mp hm).2
    have hm_ne0 : m ≠ e0 := (Finset.mem_erase.mp hm').1
    have hm_sup : m ∈ p.support := (Finset.mem_erase.mp hm').2
    rcases hsupp m hm_sup with (hA | ⟨h0, h1⟩) | (hB | ⟨h0, h1⟩)
    · have hm1_pos : 1 ≤ m 1 := by
        by_contra hlt
        have h1z : m 1 = 0 := by omega
        have h0v : m 0 = 2 * k + 1 := by omega
        exact hm_ne1 (by rw [finsupp_eq_mon m, h0v, h1z])
      have hm1_le : m 1 ≤ k := by omega
      refine Finset.mem_union_left UB (Finset.mem_image.mpr ⟨m 1, Finset.mem_Icc.mpr ⟨hm1_pos, hm1_le⟩, ?_⟩)
      conv_rhs => rw [finsupp_eq_mon m]
      exact mon_eq_iff.mpr ⟨by omega, rfl⟩
    · exact absurd (by rw [finsupp_eq_mon m, h0, h1]) hm_ne0
    · have hm0_pos : 1 ≤ m 0 := by
        by_contra hlt
        have h0z : m 0 = 0 := by omega
        have h1v : m 1 = 2 * k + 1 := by omega
        exact hm_ne0 (by rw [finsupp_eq_mon m, h0z, h1v])
      have hm0_le : m 0 ≤ k := by omega
      by_cases h3 : 3 * m 0 = 2 * k + 1
      · refine Finset.mem_union_left UB (Finset.mem_image.mpr ⟨m 0, Finset.mem_Icc.mpr ⟨hm0_pos, hm0_le⟩, ?_⟩)
        conv_rhs => rw [finsupp_eq_mon m]
        exact mon_eq_iff.mpr ⟨by omega, by omega⟩
      · refine Finset.mem_union_right UA (Finset.mem_image.mpr ⟨m 0,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0_pos, hm0_le⟩, h3⟩, ?_⟩)
        conv_rhs => rw [finsupp_eq_mon m]
        exact mon_eq_iff.mpr ⟨rfl, by omega⟩
    · exact absurd (by rw [finsupp_eq_mon m, h0, h1]) hm_ne1
  have he0_not_U : e0 ∉ UA ∪ UB := by
    intro h
    rcases Finset.mem_union.mp h with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨j, hj, heq⟩
      rw [Finset.mem_Icc] at hj
      have := (mon_eq_iff.mp heq).2
      omega
    · rcases Finset.mem_image.mp hB with ⟨j, hj, heq⟩
      have hjI := (Finset.mem_filter.mp hj).1
      rw [Finset.mem_Icc] at hjI
      have := (mon_eq_iff.mp heq).1
      omega
  have he1_not_U : e1 ∉ UA ∪ UB := by
    intro h
    rcases Finset.mem_union.mp h with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨j, hj, heq⟩
      rw [Finset.mem_Icc] at hj
      have := (mon_eq_iff.mp heq).2
      omega
    · rcases Finset.mem_image.mp hB with ⟨j, hj, heq⟩
      have hjI := (Finset.mem_filter.mp hj).1
      rw [Finset.mem_Icc] at hjI
      have := (mon_eq_iff.mp heq).1
      omega
  have hsum_t : ∀ t : ℝ,
      (∑ j ∈ Finset.Icc 1 k, cA j * (t ^ (2 * k + 1 - 2 * j) * (1 - t) ^ j)) +
      (∑ j ∈ Finset.Icc 1 k, cB j * (t ^ j * (1 - t) ^ (2 * k + 1 - 2 * j))) =
        1 - t ^ (2 * k + 1) - (1 - t) ^ (2 * k + 1) := by
    intro t
    have ht := heval t
    rw [eval_at_t_eq] at ht
    rw [← Finset.add_sum_erase p.support _ he0_mem] at ht
    rw [← Finset.add_sum_erase (p.support.erase e0) _ he1_in_erase] at ht
    have he0_term : p.coeff e0 * (t ^ e0 0 * (1 - t) ^ e0 1) = (1 - t) ^ (2 * k + 1) := by
      simp [hc_e0, e0, mon_zero, mon_one]
    have he1_term : p.coeff e1 * (t ^ e1 0 * (1 - t) ^ e1 1) = t ^ (2 * k + 1) := by
      simp [hc_e1, e1, mon_zero, mon_one]
    rw [he0_term, he1_term] at ht
    have hS0_eq : ∑ m ∈ S₀, p.coeff m * (t ^ m 0 * (1 - t) ^ m 1) =
        ∑ m ∈ UA ∪ UB, p.coeff m * (t ^ m 0 * (1 - t) ^ m 1) := by
      refine Finset.sum_subset hS0_sub fun m hmU hmS => ?_
      have hm_not : m ∉ p.support := by
        intro hms
        apply hmS
        refine Finset.mem_erase.mpr ⟨fun h => he1_not_U (h ▸ hmU),
          Finset.mem_erase.mpr ⟨fun h => he0_not_U (h ▸ hmU), hms⟩⟩
      simp [MvPolynomial.notMem_support_iff.mp hm_not]
    rw [hS0_eq, Finset.sum_union hDisj] at ht
    have hsumA : ∑ m ∈ UA, p.coeff m * (t ^ m 0 * (1 - t) ^ m 1) =
        ∑ j ∈ Finset.Icc 1 k, cA j * (t ^ (2 * k + 1 - 2 * j) * (1 - t) ^ j) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [cA, aMon, mon_zero, mon_one]
      · intro i _ j _ hij
        exact (mon_eq_iff.mp hij).2
    have hsumB : ∑ m ∈ UB, p.coeff m * (t ^ m 0 * (1 - t) ^ m 1) =
        ∑ j ∈ Finset.Icc 1 k, cB j * (t ^ j * (1 - t) ^ (2 * k + 1 - 2 * j)) := by
      rw [Finset.sum_image]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h3 : 3 * j = 2 * k + 1
        · simp [cB, h3]
        · simp [cB, h3, bMon, mon_zero, mon_one]
      · intro i _ j _ hij
        exact (mon_eq_iff.mp hij).1
    rw [hsumA, hsumB] at ht
    linarith
  let F : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 k, Polynomial.C (cA j) * W ^ j
  let G : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 k, Polynomial.C (cB j) * W ^ j
  let R : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 k, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j
  have hFeval : ∀ z : ℝ, F.eval z = ∑ j ∈ Finset.Icc 1 k, cA j * (z * (1 + z)) ^ j := by
    intro z
    simp [F, W, Polynomial.eval_finsetSum]
  have hGeval : ∀ z : ℝ, G.eval z = ∑ j ∈ Finset.Icc 1 k, cB j * (z * (1 + z)) ^ j := by
    intro z
    simp [G, W, Polynomial.eval_finsetSum]
  have hReval : ∀ z : ℝ, R.eval z = (1 + z) ^ (2 * k + 1) - 1 - z ^ (2 * k + 1) := by
    intro z
    have h1 : R.eval z = ∑ j ∈ Finset.Icc 1 k, (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j := by
      simp [R, W, Polynomial.eval_finsetSum]
    rw [h1, sum_alpha_eq]
  have hMain : ∀ z : ℝ, z ≠ 0 → z ≠ -1 →
      F.eval z + z ^ (2 * k + 1) * G.eval z⁻¹ = R.eval z := by
    intro z hz0 hz1
    have h1z : 1 + z ≠ 0 := by
      intro h; apply hz1; linarith
    have hst := hsum_t (1 + z)⁻¹
    have h1mt : 1 - (1 + z)⁻¹ = z * (1 + z)⁻¹ := by
      field_simp [h1z]
      ring
    rw [h1mt] at hst
    have hmul := congrArg (fun x : ℝ => (1 + z) ^ (2 * k + 1) * x) hst
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
    have hA_eq : ∑ j ∈ Finset.Icc 1 k,
        (1 + z) ^ (2 * k + 1) * (cA j * ((1 + z)⁻¹ ^ (2 * k + 1 - 2 * j) * (z * (1 + z)⁻¹) ^ j)) =
        F.eval z := by
      rw [hFeval]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hexp : 2 * k + 1 = (2 * k + 1 - 2 * j) + j + j := by omega
      rw [mul_pow, inv_pow, inv_pow]
      have hpow : (1 + z) ^ (2 * k + 1) = (1 + z) ^ (2 * k + 1 - 2 * j) * (1 + z) ^ j * (1 + z) ^ j := by
        conv_lhs => rw [hexp, pow_add, pow_add]
      rw [hpow]
      have hp1 : (1 + z) ^ (2 * k + 1 - 2 * j) ≠ 0 := pow_ne_zero _ h1z
      have hp2 : (1 + z) ^ j ≠ 0 := pow_ne_zero _ h1z
      field_simp [hp1, hp2]
      rw [mul_pow]
      ring
    have hB_eq : ∑ j ∈ Finset.Icc 1 k,
        (1 + z) ^ (2 * k + 1) * (cB j * ((1 + z)⁻¹ ^ j * (z * (1 + z)⁻¹) ^ (2 * k + 1 - 2 * j))) =
        z ^ (2 * k + 1) * G.eval z⁻¹ := by
      rw [hGeval, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hexp : 2 * k + 1 = (2 * k + 1 - 2 * j) + j + j := by omega
      have hpow1 : (1 + z) ^ (2 * k + 1) = (1 + z) ^ (2 * k + 1 - 2 * j) * (1 + z) ^ j * (1 + z) ^ j := by
        conv_lhs => rw [hexp, pow_add, pow_add]
      have hpowz : z ^ (2 * k + 1) = z ^ (2 * k + 1 - 2 * j) * z ^ j * z ^ j := by
        conv_lhs => rw [hexp, pow_add, pow_add]
      have h1zinv : 1 + z⁻¹ = (1 + z) * z⁻¹ := by
        field_simp [hz0]
        ring
      rw [h1zinv, mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, inv_pow, hpow1, hpowz]
      have hp1 : (1 + z) ^ (2 * k + 1 - 2 * j) ≠ 0 := pow_ne_zero _ h1z
      have hp2 : (1 + z) ^ j ≠ 0 := pow_ne_zero _ h1z
      have hzp : z ^ j ≠ 0 := pow_ne_zero _ hz0
      field_simp [hp1, hp2, hzp]
    have hR_eq : (1 + z) ^ (2 * k + 1) *
        (1 - (1 + z)⁻¹ ^ (2 * k + 1) - (z * (1 + z)⁻¹) ^ (2 * k + 1)) = R.eval z := by
      rw [hReval, mul_pow, inv_pow]
      have hp : (1 + z) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ h1z
      field_simp [hp]
    rw [hA_eq, hB_eq, hR_eq] at hmul
    exact hmul
  have hR_recip : ∀ z : ℝ, z ≠ 0 → z ^ (2 * k + 1) * R.eval z⁻¹ = R.eval z := by
    intro z hz0
    rw [hReval, hReval]
    have h1zinv : 1 + z⁻¹ = (1 + z) * z⁻¹ := by
      field_simp [hz0]
      ring
    rw [h1zinv, mul_pow, inv_pow]
    have hp : z ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ hz0
    field_simp [hp]
    ring
  let S : Polynomial ℝ := F + G - R
  have hS_shift : ∀ z : ℝ, S.eval (-1 - z) = S.eval z := by
    intro z
    simp only [S, Polynomial.eval_sub, Polynomial.eval_add, F, G, R, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, W_pow_eval_inv_shift]
  have hS_anti : ∀ z : ℝ, z ≠ 0 → z ≠ -1 → S.eval z + z ^ (2 * k + 1) * S.eval z⁻¹ = 0 := by
    intro z hz0 hz1
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hzi1 : z⁻¹ ≠ -1 := by
      intro h
      apply hz1
      have := congrArg Inv.inv h
      simpa using this
    have hm1 := hMain z hz0 hz1
    have hm2 := hMain z⁻¹ hzi0 hzi1
    rw [inv_inv] at hm2
    have hm2' := congrArg (fun x => z ^ (2 * k + 1) * x) hm2
    rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, one_mul,
      hR_recip z hz0] at hm2'
    simp only [S, Polynomial.eval_sub, Polynomial.eval_add]
    have hrr := hR_recip z hz0
    linarith
  have hS_zero_eval : ∀ z : ℝ, z ≠ 0 → z ≠ -1 → S.eval z = 0 := by
    intro z hz0 hz1
    have h1z : 1 + z ≠ 0 := by intro h; apply hz1; linarith
    let z₁ : ℝ := -1 - z⁻¹
    let z₂ : ℝ := -(1 + z)⁻¹
    have hz₁_eq : z₁ = -(1 + z) * z⁻¹ := by
      simp only [z₁]
      field_simp [hz0]
      ring
    have hz₁0 : z₁ ≠ 0 := by
      rw [hz₁_eq]
      exact mul_ne_zero (neg_ne_zero.mpr h1z) (inv_ne_zero hz0)
    have hz₁1 : z₁ ≠ -1 := by
      intro h
      simp only [z₁] at h
      have : z⁻¹ = 0 := by linarith
      exact inv_ne_zero hz0 this
    have hz₂0 : z₂ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h1z)
    have hz₂1 : z₂ ≠ -1 := by
      intro h
      simp only [z₂] at h
      have hinv : (1 + z)⁻¹ = 1 := by linarith
      have : 1 + z = 1 := by simpa using congrArg Inv.inv hinv
      exact hz0 (by linarith)
    have hstep1 : z ^ (2 * k + 1) * S.eval z₁ = - S.eval z := by
      have h1 := hS_anti z hz0 hz1
      have hsh : S.eval z₁ = S.eval z⁻¹ := hS_shift z⁻¹
      rw [← hsh] at h1
      linarith
    have hz₂_eq : z₂ = -1 - z₁⁻¹ := by
      simp only [z₂, hz₁_eq]
      field_simp [h1z, hz0]
      ring
    have hstep2 : z₁ ^ (2 * k + 1) * S.eval z₂ = - S.eval z₁ := by
      have h1 := hS_anti z₁ hz₁0 hz₁1
      have hsh : S.eval z₂ = S.eval z₁⁻¹ := by rw [hz₂_eq]; exact hS_shift z₁⁻¹
      rw [← hsh] at h1
      linarith
    have hz_eq : z = -1 - z₂⁻¹ := by
      simp only [z₂]
      field_simp [h1z]
      ring
    have hstep3 : z₂ ^ (2 * k + 1) * S.eval z = - S.eval z₂ := by
      have h1 := hS_anti z₂ hz₂0 hz₂1
      have hsh : S.eval z = S.eval z₂⁻¹ := by conv_lhs => rw [hz_eq]; exact hS_shift z₂⁻¹
      rw [← hsh] at h1
      linarith
    have hprod1 : z * z₁ * z₂ = 1 := by
      simp only [hz₁_eq, z₂]
      field_simp [hz0, h1z]
    have hchain : (z * z₁ * z₂) ^ (2 * k + 1) * S.eval z = - S.eval z := by
      calc
        (z * z₁ * z₂) ^ (2 * k + 1) * S.eval z
            = z ^ (2 * k + 1) * (z₁ ^ (2 * k + 1) * (z₂ ^ (2 * k + 1) * S.eval z)) := by
              rw [mul_pow, mul_pow]; ring
        _ = z ^ (2 * k + 1) * (z₁ ^ (2 * k + 1) * (- S.eval z₂)) := by rw [hstep3]
        _ = -(z ^ (2 * k + 1) * (z₁ ^ (2 * k + 1) * S.eval z₂)) := by ring
        _ = -(z ^ (2 * k + 1) * (- S.eval z₁)) := by rw [hstep2]
        _ = z ^ (2 * k + 1) * S.eval z₁ := by ring
        _ = - S.eval z := hstep1
    rw [hprod1, one_pow, one_mul] at hchain
    linarith
  have hS_zero : S = 0 := poly_eq_of_eval_ne fun z hz0 hz1 => by
    rw [hS_zero_eval z hz0 hz1, Polynomial.eval_zero]
  have hS_sum : ∑ j ∈ Finset.Icc 1 k,
      Polynomial.C (cA j + cB j - (lucasCoeff (2 * k + 1) j : ℝ)) * W ^ j = 0 := by
    have hrew : S = ∑ j ∈ Finset.Icc 1 k,
        Polynomial.C (cA j + cB j - (lucasCoeff (2 * k + 1) j : ℝ)) * W ^ j := by
      simp only [S, F, G, R, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, map_add]
      ring
    rw [← hrew, hS_zero]
  have hcSum : ∀ j ∈ Finset.Icc 1 k, cA j + cB j = (lucasCoeff (2 * k + 1) j : ℝ) := by
    intro j hj
    have h0 := sum_W_eq_zero_imp hS_sum j hj
    linarith
  let degMap : (Fin 2 →₀ ℕ) → ℕ := fun m => 2 * k + 1 - (m 0 + m 1)
  have hImg : S₀.image degMap = Finset.Icc 1 k := by
    apply Finset.Subset.antisymm
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨m, hmS, rfl⟩
      have hmU := hS0_sub hmS
      rcases Finset.mem_union.mp hmU with hmA | hmB
      · rcases Finset.mem_image.mp hmA with ⟨i, hi, rfl⟩
        rw [Finset.mem_Icc] at hi ⊢
        simp only [degMap, aMon, mon_zero, mon_one]
        omega
      · rcases Finset.mem_image.mp hmB with ⟨i, hi, rfl⟩
        have hiI := (Finset.mem_filter.mp hi).1
        rw [Finset.mem_Icc] at hiI ⊢
        simp only [degMap, bMon, mon_zero, mon_one]
        omega
    · intro j hj
      have hjI := Finset.mem_Icc.mp hj
      have hsum_pos : 0 < cA j + cB j := by
        rw [hcSum j hj]
        exact Nat.cast_pos.mpr (lucasCoeff_pos hjI.1 hjI.2)
      by_cases hA0 : cA j = 0
      · have hB_ne : cB j ≠ 0 := by linarith
        have h3 : 3 * j ≠ 2 * k + 1 := by
          intro h3; apply hB_ne; simp [cB, h3]
        have hp_ne : p.coeff (bMon k j) ≠ 0 := by simpa [cB, h3] using hB_ne
        have hm_sup : bMon k j ∈ p.support := MvPolynomial.mem_support_iff.mpr hp_ne
        have hm_S0 : bMon k j ∈ S₀ := by
          refine Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).1; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).1; omega, hm_sup⟩⟩
        refine Finset.mem_image.mpr ⟨bMon k j, hm_S0, ?_⟩
        simp only [degMap, bMon, mon_zero, mon_one]
        omega
      · have hm_sup : aMon k j ∈ p.support := MvPolynomial.mem_support_iff.mpr hA0
        have hm_S0 : aMon k j ∈ S₀ := by
          refine Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).2; omega,
            Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).2; omega, hm_sup⟩⟩
        refine Finset.mem_image.mpr ⟨aMon k j, hm_S0, ?_⟩
        simp only [degMap, aMon, mon_zero, mon_one]
        omega
  have hInj : Set.InjOn degMap (S₀ : Set (Fin 2 →₀ ℕ)) := by
    apply Finset.injOn_of_card_image_eq
    rw [hImg, hS0_card, Nat.card_Icc]
    omega
  have hExcl : ∀ j ∈ Finset.Icc 1 k, cA j = 0 ∨ cB j = 0 := by
    intro j hj
    by_contra hboth
    push Not at hboth
    obtain ⟨hA_ne, hB_ne⟩ := hboth
    have hjI := Finset.mem_Icc.mp hj
    have h3 : 3 * j ≠ 2 * k + 1 := by
      intro h3; apply hB_ne; simp [cB, h3]
    have hpB_ne : p.coeff (bMon k j) ≠ 0 := by simpa [cB, h3] using hB_ne
    have hA_S0 : aMon k j ∈ S₀ := by
      refine Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).2; omega,
        Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).2; omega,
          MvPolynomial.mem_support_iff.mpr hA_ne⟩⟩
    have hB_S0 : bMon k j ∈ S₀ := by
      refine Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).1; omega,
        Finset.mem_erase.mpr ⟨fun h => by have := (mon_eq_iff.mp h).1; omega,
          MvPolynomial.mem_support_iff.mpr hpB_ne⟩⟩
    have hdeg_eq : degMap (aMon k j) = degMap (bMon k j) := by
      simp only [degMap, aMon, bMon, mon_zero, mon_one]
      omega
    have hmon_eq : aMon k j = bMon k j := hInj hA_S0 hB_S0 hdeg_eq
    have := (mon_eq_iff.mp hmon_eq).1
    omega
  let J : Finset ℕ := (Finset.Icc 1 k).filter (fun j => cB j ≠ 0)
  let I : Finset ℕ := (Finset.Icc 1 k).filter (fun j => cA j ≠ 0 ∧ 3 * j ≠ 2 * k + 1)
  have hJ_val : ∀ j ∈ J, cB j = (lucasCoeff (2 * k + 1) j : ℝ) := by
    intro j hj
    obtain ⟨hjI, hBne⟩ := Finset.mem_filter.mp hj
    rcases hExcl j hjI with hA0 | hB0
    · have := hcSum j hjI; linarith
    · exact absurd hB0 hBne
  have hI_val : ∀ j ∈ I, cA j = (lucasCoeff (2 * k + 1) j : ℝ) := by
    intro j hj
    obtain ⟨hjI, hAne, _⟩ := Finset.mem_filter.mp hj
    rcases hExcl j hjI with hA0 | hB0
    · exact absurd hA0 hAne
    · have := hcSum j hjI; linarith
  have hG_recip : ∀ z : ℝ, z ≠ 0 → z ≠ -1 → z ^ (2 * k + 1) * G.eval z⁻¹ = G.eval z := by
    intro z hz0 hz1
    have h1 := hMain z hz0 hz1
    have h2 : F.eval z + G.eval z = R.eval z := by
      have := hS_zero_eval z hz0 hz1
      simp only [S, Polynomial.eval_sub, Polynomial.eval_add] at this
      linarith
    linarith
  have hG_poly_eq :
      ∑ j ∈ J, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j =
      ∑ j ∈ J, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j := by
    apply poly_eq_of_eval_ne
    intro z hz0 hz1
    have hL : (∑ j ∈ J, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j).eval z = G.eval z := by
      simp only [G, Polynomial.eval_finsetSum]
      symm
      rw [← Finset.sum_subset (s₁ := J) (Finset.filter_subset _ _)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hJ_val j hj]
      · intro j hj hjn
        have hB0 : cB j = 0 := by
          by_contra hne
          exact hjn (Finset.mem_filter.mpr ⟨hj, hne⟩)
        simp [hB0]
    have hR : (∑ j ∈ J, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j).eval z =
        z ^ (2 * k + 1) * G.eval z⁻¹ := by
      rw [hGeval, Finset.mul_sum, Polynomial.eval_finsetSum]
      symm
      rw [← Finset.sum_subset (s₁ := J) (Finset.filter_subset _ _)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        rw [hJ_val j hj]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_add, Polynomial.eval_one]
        have hexp : 2 * k + 1 = (2 * k + 1 - 2 * j) + j + j := by omega
        have hpowz : z ^ (2 * k + 1) = z ^ (2 * k + 1 - 2 * j) * z ^ j * z ^ j := by
          conv_lhs => rw [hexp, pow_add, pow_add]
        have h1zinv : 1 + z⁻¹ = (1 + z) * z⁻¹ := by field_simp [hz0]; ring
        rw [h1zinv, mul_pow, mul_pow, inv_pow, hpowz]
        have hzp : z ^ j ≠ 0 := pow_ne_zero _ hz0
        field_simp [hzp]
      · intro j hj hjn
        have hB0 : cB j = 0 := by
          by_contra hne
          exact hjn (Finset.mem_filter.mpr ⟨hj, hne⟩)
        simp [hB0]
    rw [hL, hR, hG_recip z hz0 hz1]
  have hF_recip : ∀ z : ℝ, z ≠ 0 → z ≠ -1 → z ^ (2 * k + 1) * F.eval z⁻¹ = F.eval z := by
    intro z hz0 hz1
    have h1 := hG_recip z hz0 hz1
    have h2 : F.eval z + G.eval z = R.eval z := by
      have := hS_zero_eval z hz0 hz1
      simp only [S, Polynomial.eval_sub, Polynomial.eval_add] at this
      linarith
    have hzi0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    have hzi1 : z⁻¹ ≠ -1 := by
      intro h; apply hz1; have := congrArg Inv.inv h; simpa using this
    have h3 : F.eval z⁻¹ + G.eval z⁻¹ = R.eval z⁻¹ := by
      have := hS_zero_eval z⁻¹ hzi0 hzi1
      simp only [S, Polynomial.eval_sub, Polynomial.eval_add] at this
      linarith
    have h4 := congrArg (fun x => z ^ (2 * k + 1) * x) h3
    rw [mul_add, h1, hR_recip z hz0] at h4
    linarith
  have hI_poly_eq :
      ∑ j ∈ I, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) * W ^ j =
      ∑ j ∈ I, Polynomial.C (lucasCoeff (2 * k + 1) j : ℝ) *
        Polynomial.X ^ (2 * k + 1 - 2 * j) * (1 + Polynomial.X) ^ j := by
    apply poly_eq_of_eval_ne
    intro z hz0 hz1
    have hsh : ∀ j ∈ Finset.Icc 1 k, 3 * j = 2 * k + 1 →
        z ^ (2 * k + 1) * (z⁻¹ * (1 + z⁻¹)) ^ j = (z * (1 + z)) ^ j := by
      intro j _ h3
      have h1zinv : 1 + z⁻¹ = (1 + z) * z⁻¹ := by field_simp [hz0]; ring
      have hpowz : z ^ (2 * k + 1) = z ^ j * z ^ j * z ^ j := by
        rw [← h3, show 3 * j = j + j + j by omega, pow_add, pow_add]
      rw [h1zinv, mul_pow, mul_pow, mul_pow, inv_pow, hpowz]
      have hzp : z ^ j ≠ 0 := pow_ne_zero _ hz0
      field_simp [hzp]
    have hF_split : F.eval z =
        (∑ j ∈ I, (lucasCoeff (2 * k + 1) j : ℝ) * (z * (1 + z)) ^ j) +
        (∑ j ∈ (Finset.Icc 1 k).filter (fun j => 3 * j = 2 * k + 1),
          cA j * (z * (1 + z)) ^ j) := by
      rw [hFeval]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k)
        (fun j => 3 * j = 2 * k + 1) (fun j => cA j * (z * (1 + z)) ^ j)
      rw [← hpart, add_comm]
      congr 1
      symm
      rw [← Finset.sum_subset (s₁ := I) (s₂ := (Finset.Icc 1 k).filter (fun j => ¬ 3 * j = 2 * k + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [hI_val j hj]
      · intro j hj
        obtain ⟨hjI, _, h3⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hjI, h3⟩
      · intro j hj hjn
        obtain ⟨hjI, h3⟩ := Finset.mem_filter.mp hj
        have hA0 : cA j = 0 := by
          by_contra hne
          exact hjn (Finset.mem_filter.mpr ⟨hjI, hne, h3⟩)
        simp [hA0]
    have hF_inv_split : z ^ (2 * k + 1) * F.eval z⁻¹ =
        (∑ j ∈ I, (lucasCoeff (2 * k + 1) j : ℝ) *
          z ^ (2 * k + 1 - 2 * j) * (1 + z) ^ j) +
        (∑ j ∈ (Finset.Icc 1 k).filter (fun j => 3 * j = 2 * k + 1),
          cA j * (z * (1 + z)) ^ j) := by
      rw [hFeval, Finset.mul_sum]
      have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 k)
        (fun j => 3 * j = 2 * k + 1) (fun j => z ^ (2 * k + 1) * (cA j * (z⁻¹ * (1 + z⁻¹)) ^ j))
      rw [← hpart, add_comm]
      congr 1
      · symm
        rw [← Finset.sum_subset (s₁ := I) (s₂ := (Finset.Icc 1 k).filter (fun j => ¬ 3 * j = 2 * k + 1))]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          rw [hI_val j hj]
          have hexp : 2 * k + 1 = (2 * k + 1 - 2 * j) + j + j := by omega
          have hpowz : z ^ (2 * k + 1) = z ^ (2 * k + 1 - 2 * j) * z ^ j * z ^ j := by
            conv_lhs => rw [hexp, pow_add, pow_add]
          have h1zinv : 1 + z⁻¹ = (1 + z) * z⁻¹ := by field_simp [hz0]; ring
          rw [h1zinv, mul_pow, mul_pow, inv_pow, hpowz]
          have hzp : z ^ j ≠ 0 := pow_ne_zero _ hz0
          field_simp [hzp]
        · intro j hj
          obtain ⟨hjI, _, h3⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨hjI, h3⟩
        · intro j hj hjn
          obtain ⟨hjI, h3⟩ := Finset.mem_filter.mp hj
          have hA0 : cA j = 0 := by
            by_contra hne
            exact hjn (Finset.mem_filter.mpr ⟨hjI, hne, h3⟩)
          simp [hA0]
      · refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hjI, h3⟩ := Finset.mem_filter.mp hj
        rw [mul_left_comm, hsh j hjI h3]
    have hEq := hF_recip z hz0 hz1
    rw [hF_split, hF_inv_split] at hEq
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, W]
    linarith
  by_cases h1J : 1 ∈ J
  · have h1I : 1 ∉ I := by
      intro h1I
      have h1Icc : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hBne := (Finset.mem_filter.mp h1J).2
      have hAne := (Finset.mem_filter.mp h1I).2.1
      rcases hExcl 1 h1Icc with hA0 | hB0
      · exact hAne hA0
      · exact hBne hB0
    have hI_empty : I = ∅ :=
      self_recip_subset_empty (Finset.filter_subset _ _) h1I
        (fun j hj => (Finset.mem_filter.mp hj).2.2) hI_poly_eq
    right
    intro m hm
    by_cases hme0 : m = e0
    · left; rw [hme0]; simp [e0, mon_zero, mon_one]
    · by_cases hme1 : m = e1
      · right; rw [hme1]; simp [e1, mon_zero, mon_one]
      · have hmS0 : m ∈ S₀ :=
          Finset.mem_erase.mpr ⟨hme1, Finset.mem_erase.mpr ⟨hme0, hm⟩⟩
        rcases Finset.mem_union.mp (hS0_sub hmS0) with hmA | hmB
        · rcases Finset.mem_image.mp hmA with ⟨j, hjI, rfl⟩
          have hAne : cA j ≠ 0 := MvPolynomial.mem_support_iff.mp hm
          have h3 : 3 * j = 2 * k + 1 := by
            by_contra h3ne
            have : j ∈ I := Finset.mem_filter.mpr ⟨hjI, hAne, h3ne⟩
            rw [hI_empty] at this
            exact Finset.notMem_empty j this
          left
          rw [Finset.mem_Icc] at hjI
          simp only [aMon, mon_zero, mon_one]
          omega
        · rcases Finset.mem_image.mp hmB with ⟨j, hj, rfl⟩
          have hjI := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
          left
          simp only [bMon, mon_zero, mon_one]
          omega
  · have hJ_empty : J = ∅ :=
      self_recip_subset_empty (Finset.filter_subset _ _) h1J
        (fun j hj => by
          have hBne := (Finset.mem_filter.mp hj).2
          intro h3; apply hBne; simp [cB, h3])
        hG_poly_eq
    left
    intro m hm
    by_cases hme0 : m = e0
    · right; rw [hme0]; simp [e0, mon_zero, mon_one]
    · by_cases hme1 : m = e1
      · left; rw [hme1]; simp [e1, mon_zero, mon_one]
      · have hmS0 : m ∈ S₀ :=
          Finset.mem_erase.mpr ⟨hme1, Finset.mem_erase.mpr ⟨hme0, hm⟩⟩
        rcases Finset.mem_union.mp (hS0_sub hmS0) with hmA | hmB
        · rcases Finset.mem_image.mp hmA with ⟨j, hjI, rfl⟩
          rw [Finset.mem_Icc] at hjI
          left
          simp only [aMon, mon_zero, mon_one]
          omega
        · rcases Finset.mem_image.mp hmB with ⟨j, hj, rfl⟩
          obtain ⟨hjI, h3⟩ := Finset.mem_filter.mp hj
          have hpne : p.coeff (bMon k j) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
          have hBne : cB j ≠ 0 := by simpa [cB, h3] using hpne
          have : j ∈ J := Finset.mem_filter.mpr ⟨hjI, hBne⟩
          rw [hJ_empty] at this
          exact absurd this (Finset.notMem_empty j)

end OMA.A143106H2

theorem OMA.solution : OMA.R_oeis_a143106_R1.H2 := by
  intro k p hp hsupp
  by_cases hk : 2 ≤ k
  · exact OMA.A143106H2.h2_of_ge_two hk p hp hsupp
  · left
    intro m hm
    have hs := hsupp m hm
    omega
