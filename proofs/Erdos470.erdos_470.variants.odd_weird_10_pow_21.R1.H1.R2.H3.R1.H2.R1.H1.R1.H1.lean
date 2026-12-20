import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H1.R1.H1`

Symbolic subset-sum coverage proof for primitive odd abundant numbers `n = 315 * p1^a1 * p2^a2 * p3^a3 * p4^a4`
with `107 ≤ p1 ≤ 401` and `p1 < p2 < p3 < p4`.
Credit: @EtienneLefranc
-/

namespace OMA.P_Erdos470_315_H1

open Finset ArithmeticFunction
open scoped BigOperators

/- ### Part 1: Subset-sum reachability and interval coverage -/

private def Reach (A : Finset ℕ) (x : ℕ) : Prop :=
  ∃ T ⊆ A, ∑ d ∈ T, d = x

private def Covers (A : Finset ℕ) (L : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ (∑ d ∈ A, d) - L → Reach A x

private lemma reach_zero (A : Finset ℕ) : Reach A 0 :=
  ⟨∅, empty_subset A, by simp⟩

private lemma reach_self (A : Finset ℕ) : Reach A (∑ d ∈ A, d) :=
  ⟨A, Subset.rfl, rfl⟩

private lemma reach_singleton {A : Finset ℕ} {d : ℕ} (hd : d ∈ A) : Reach A d :=
  ⟨{d}, singleton_subset_iff.mpr hd, by simp⟩

private lemma reach_mono {A B : Finset ℕ} {x : ℕ} (hAB : A ⊆ B) (hx : Reach A x) :
    Reach B x := by
  obtain ⟨T, hT, rfl⟩ := hx
  exact ⟨T, hT.trans hAB, rfl⟩

private lemma reach_symm {A : Finset ℕ} {x : ℕ} (hx : Reach A x) :
    Reach A ((∑ d ∈ A, d) - x) := by
  obtain ⟨T, hT, rfl⟩ := hx
  refine ⟨A \ T, sdiff_subset, ?_⟩
  have h := Finset.sum_sdiff hT (f := fun d : ℕ => d)
  omega

private lemma reach_union_disj {A B : Finset ℕ} {a b : ℕ}
    (hdisj : Disjoint A B) (ha : Reach A a) (hb : Reach B b) :
    Reach (A ∪ B) (a + b) := by
  obtain ⟨Ta, hTa, rfl⟩ := ha
  obtain ⟨Tb, hTb, rfl⟩ := hb
  refine ⟨Ta ∪ Tb, union_subset_union hTa hTb, ?_⟩
  exact Finset.sum_union (Disjoint.mono hTa hTb hdisj)

private lemma reach_scale {A : Finset ℕ} {x p : ℕ} (hp : 0 < p) (hx : Reach A x) :
    Reach (A.image (· * p)) (x * p) := by
  obtain ⟨T, hT, rfl⟩ := hx
  refine ⟨T.image (· * p), image_subset_image hT, ?_⟩
  rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp hab), Finset.sum_mul]

private lemma reach_insert {A : Finset ℕ} {d x : ℕ} (hd : d ∉ A) (hx : Reach A x) :
    Reach (insert d A) (x + d) := by
  obtain ⟨T, hT, rfl⟩ := hx
  refine ⟨insert d T, insert_subset_insert d hT, ?_⟩
  rw [Finset.sum_insert (fun h => hd (hT h)), add_comm]

private lemma covers_of_half {A : Finset ℕ} {L : ℕ}
    (hhalf : ∀ x, L ≤ x → 2 * x ≤ ∑ d ∈ A, d → Reach A x) :
    Covers A L := by
  intro x hlo hhi
  by_cases h : 2 * x ≤ ∑ d ∈ A, d
  · exact hhalf x hlo h
  · have hsub : Reach A ((∑ d ∈ A, d) - x) := hhalf ((∑ d ∈ A, d) - x) (by omega) (by omega)
    have heq : (∑ d ∈ A, d) - ((∑ d ∈ A, d) - x) = x := by omega
    simpa [heq] using reach_symm hsub

private lemma covers_insert {A : Finset ℕ} {L d : ℕ} (hd : d ∉ A)
    (hcov : Covers A L) (hstep : d + 2 * L ≤ (∑ x ∈ A, x) + 1) :
    Covers (insert d A) L := by
  intro x hlo hhi
  rw [Finset.sum_insert hd] at hhi
  by_cases hx : x ≤ (∑ y ∈ A, y) - L
  · exact reach_mono (subset_insert d A) (hcov x hlo hx)
  · have hsub : Reach A (x - d) := hcov (x - d) (by omega) (by omega)
    have heq : x - d + d = x := by omega
    simpa [heq] using reach_insert hd hsub

/- ### Part 2: Divisors of 315 -/

private lemma sum_properDivisors_315 : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := by decide

private lemma sum_divisors_315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by decide

private lemma covers_base_25 : Covers ({1, 3, 5, 7, 9} : Finset ℕ) 3 := by
  have hsum : ∑ d ∈ ({1, 3, 5, 7, 9} : Finset ℕ), d = 25 := by decide
  intro x hlo hhi
  rw [hsum] at hhi
  have hle : x ≤ 22 := by omega
  interval_cases x
  · exact ⟨{3}, by decide, by decide⟩
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{5}, by decide, by decide⟩
  · exact ⟨{1, 5}, by decide, by decide⟩
  · exact ⟨{7}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{9}, by decide, by decide⟩
  · exact ⟨{1, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 7}, by decide, by decide⟩
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 9}, by decide, by decide⟩
  · exact ⟨{5, 9}, by decide, by decide⟩
  · exact ⟨{1, 5, 9}, by decide, by decide⟩
  · exact ⟨{7, 9}, by decide, by decide⟩
  · exact ⟨{1, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 9}, by decide, by decide⟩
  · exact ⟨{3, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 3, 7, 9}, by decide, by decide⟩
  · exact ⟨{5, 7, 9}, by decide, by decide⟩
  · exact ⟨{1, 5, 7, 9}, by decide, by decide⟩

private lemma covers_315_proper : Covers (315 : ℕ).properDivisors 3 := by
  have hC15 := covers_insert (d := 15) (by decide) covers_base_25 (by decide)
  have hC21 := covers_insert (d := 21) (by decide) hC15 (by decide)
  have hC35 := covers_insert (d := 35) (by decide) hC21 (by decide)
  have hC45 := covers_insert (d := 45) (by decide) hC35 (by decide)
  have hC63 := covers_insert (d := 63) (by decide) hC45 (by decide)
  have hC105 := covers_insert (d := 105) (by decide) hC63 (by decide)
  have heq : (insert 105 (insert 63 (insert 45 (insert 35 (insert 21 (insert 15
      ({1, 3, 5, 7, 9} : Finset ℕ))))))) = (315 : ℕ).properDivisors := by decide
  rwa [heq] at hC105

private lemma reach_315_proper {x : ℕ}
    (hx : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ 306) ∨ x = 308 ∨ x = 309) :
    Reach (315 : ℕ).properDivisors x := by
  have h1 : Reach (315 : ℕ).properDivisors 1 := reach_singleton (by decide)
  rcases hx with rfl | rfl | ⟨hlo, hhi⟩ | rfl | rfl
  · exact reach_zero _
  · exact h1
  · exact covers_315_proper x hlo (by rw [sum_properDivisors_315]; omega)
  · simpa [sum_properDivisors_315] using reach_symm h1
  · simpa [sum_properDivisors_315] using reach_self (315 : ℕ).properDivisors

private lemma reach_315_div {x : ℕ}
    (hle : x ≤ 624)
    (hnot : x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 313 ∧ x ≠ 314 ∧ x ≠ 317 ∧ x ≠ 622) :
    Reach (315 : ℕ).divisors x := by
  have hdiv : (315 : ℕ).divisors = insert 315 (315 : ℕ).properDivisors := by decide
  have hnotmem : (315 : ℕ) ∉ (315 : ℕ).properDivisors := by decide
  rw [hdiv]
  by_cases hsmall : x ≤ 309
  · exact reach_mono (subset_insert 315 _) (reach_315_proper (by omega))
  · have hsub := reach_315_proper (x := x - 315) (by omega)
    have heq : x - 315 + 315 = x := by omega
    simpa [heq] using reach_insert hnotmem hsub

private lemma reach_315_div_intervals {x : ℕ}
    (hx : (3 ≤ x ∧ x ≤ 306) ∨ (318 ≤ x ∧ x ≤ 621)) :
    Reach (315 : ℕ).divisors x :=
  reach_315_div (by omega) (by omega)

/- ### Part 3: Proper-divisor multiplicative decompositions and lifting -/

private lemma sum_properDivisors_eq {m : ℕ} (_hm : 0 < m) :
    ∑ d ∈ m.properDivisors, d = sigma 1 m - m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma divisors_eq_insert_proper {m : ℕ} (hm : 0 < m) :
    m.divisors = insert m m.properDivisors := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
  constructor
  · rintro ⟨hd, _⟩
    rcases lt_or_eq_of_le (Nat.le_of_dvd hm hd) with hlt | rfl
    · exact Or.inr ⟨hd, hlt⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hd, _⟩)
    · exact ⟨dvd_rfl, hm.ne'⟩
    · exact ⟨hd, hm.ne'⟩

private lemma not_mem_properDivisors_self (m : ℕ) : m ∉ m.properDivisors := by
  simp [Nat.mem_properDivisors]

private lemma properDivisors_subset_mul {a b : ℕ} (_ha : 0 < a) (hb : 0 < b) :
    a.properDivisors ⊆ (a * b).properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_mul_of_dvd_left hd.1 b, lt_of_lt_of_le hd.2 (Nat.le_mul_of_pos_right a hb)⟩

private lemma divisors_subset_properDivisors_mul {a b : ℕ} (ha : 0 < a) (hb : 1 < b) :
    a.divisors ⊆ (a * b).properDivisors := by
  intro d hd
  rw [Nat.mem_divisors] at hd
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_of_dvd_left hd.1 b,
    lt_of_le_of_lt (Nat.le_of_dvd ha hd.1) (lt_mul_of_one_lt_right ha hb)⟩

private lemma properDivisors_mul_prime_pow_succ {M p e : ℕ}
    (hM : 0 < M) (hp : p.Prime) (hcop : p.Coprime M) :
    (M * p ^ (e + 1)).properDivisors =
      M.divisors ∪ (M * p ^ e).properDivisors.image (· * p) ∧
    Disjoint M.divisors ((M * p ^ e).properDivisors.image (· * p)) := by
  constructor
  · ext d
    simp only [Nat.mem_properDivisors, Finset.mem_union, Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, hlt⟩
      by_cases hpd : p ∣ d
      · obtain ⟨k, rfl⟩ := hpd
        right
        refine ⟨k, ⟨?_, ?_⟩, mul_comm k p⟩
        · have hdvd' : p * k ∣ p * (M * p ^ e) := by
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hdvd
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd'
        · have hlt' : p * k < p * (M * p ^ e) := by
            simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hlt
          exact (mul_lt_mul_iff_right₀ hp.pos).mp hlt'
      · left
        have hcop_d : p.Coprime d := (hp.coprime_iff_not_dvd).mpr hpd
        have hcop_pe : (p ^ (e + 1)).Coprime d := hcop_d.pow_left (e + 1)
        exact ⟨hcop_pe.symm.dvd_of_dvd_mul_right hdvd, hM.ne'⟩
    · rintro (⟨hdvd, _⟩ | ⟨k, ⟨hkdvd, hklt⟩, rfl⟩)
      · refine ⟨dvd_mul_of_dvd_left hdvd _, ?_⟩
        have hle : d ≤ M := Nat.le_of_dvd hM hdvd
        have h1 : 1 < p ^ (e + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero e)
        exact hle.trans_lt (lt_mul_of_one_lt_right hM h1)
      · refine ⟨?_, ?_⟩
        · have h1 : k * p ∣ M * p ^ e * p := Nat.mul_dvd_mul_right hkdvd p
          simpa [pow_succ, mul_assoc] using h1
        · have h1 : k * p < M * p ^ e * p := Nat.mul_lt_mul_of_pos_right hklt hp.pos
          simpa [pow_succ, mul_assoc] using h1
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Nat.mem_divisors] at hd1
    rw [Finset.mem_image] at hd2
    obtain ⟨k, _, rfl⟩ := hd2
    have hpd : p ∣ M := dvd_trans ⟨k, mul_comm k p⟩ hd1.1
    exact hp.not_dvd_one (Nat.dvd_gcd dvd_rfl hpd |>.trans (by rw [hcop.gcd_eq_one]))

private lemma reach_proper_ext {M : ℕ} (hM : 1 < M) (hcov : Covers M.properDivisors 3)
    {x : ℕ} (hx : x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ (∑ d ∈ M.properDivisors, d) - 3) ∨
      x = (∑ d ∈ M.properDivisors, d) - 1 ∨ x = ∑ d ∈ M.properDivisors, d) :
    Reach M.properDivisors x := by
  have h1 : Reach M.properDivisors 1 :=
    reach_singleton (Nat.mem_properDivisors.mpr ⟨one_dvd M, hM⟩)
  rcases hx with rfl | rfl | ⟨hlo, hhi⟩ | rfl | rfl
  · exact reach_zero _
  · exact h1
  · exact hcov x hlo hhi
  · exact reach_symm h1
  · exact reach_self _

private lemma reach_div_ext {M : ℕ} (hM : 1 < M) (hcov : Covers M.properDivisors 3)
    {x : ℕ}
    (hx : (x = 0 ∨ x = 1 ∨ (3 ≤ x ∧ x ≤ (∑ d ∈ M.properDivisors, d) - 3) ∨
        x = (∑ d ∈ M.properDivisors, d) - 1 ∨ x = ∑ d ∈ M.properDivisors, d) ∨
      (M ≤ x ∧ (x - M = 0 ∨ x - M = 1 ∨ (3 ≤ x - M ∧ x - M ≤ (∑ d ∈ M.properDivisors, d) - 3) ∨
        x - M = (∑ d ∈ M.properDivisors, d) - 1 ∨ x - M = ∑ d ∈ M.properDivisors, d))) :
    Reach M.divisors x := by
  rw [divisors_eq_insert_proper (by omega)]
  rcases hx with h | ⟨hle, h⟩
  · exact reach_mono (subset_insert M _) (reach_proper_ext hM hcov h)
  · have hr := reach_proper_ext hM hcov h
    have heq : x - M + M = x := by omega
    simpa [heq] using reach_insert (not_mem_properDivisors_self M) hr

/-- One step for `Covers _ 3` when `2 * p + 5 ≤ S_M`. -/
private lemma covers3_step_small {M B p : ℕ}
    (hM : 1 < M) (hB : 1 < B) (hp : p.Prime)
    (hcovM : Covers M.properDivisors 3)
    (hcovB : Covers B.properDivisors 3)
    (hsmall : 2 * p + 5 ≤ ∑ d ∈ M.properDivisors, d)
    (hSle : ∑ d ∈ M.properDivisors, d ≤ ∑ d ∈ B.properDivisors, d)
    (hMle : M + 5 ≤ (∑ d ∈ M.properDivisors, d) + p * (∑ d ∈ B.properDivisors, d))
    (hdecomp : (B * p).properDivisors = M.divisors ∪ B.properDivisors.image (· * p))
    (hdisj : Disjoint M.divisors (B.properDivisors.image (· * p))) :
    Covers (B * p).properDivisors 3 := by
  have hMsub : M.properDivisors ⊆ M.divisors := Nat.properDivisors_subset_divisors
  have hdisjP : Disjoint M.properDivisors (B.properDivisors.image (· * p)) :=
    Disjoint.mono_left hMsub hdisj
  set SM := ∑ d ∈ M.properDivisors, d
  set SB := ∑ d ∈ B.properDivisors, d
  have hU : Covers (M.properDivisors ∪ B.properDivisors.image (· * p)) 3 := by
    apply covers_of_half
    intro x hlo hhi
    rw [Finset.sum_union hdisjP,
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp.pos hab),
      ← Finset.sum_mul] at hhi
    have hppos : 0 < p := hp.pos
    have hp2 : 2 ≤ p := hp.two_le
    set b0 := (x - 3) / p
    have hb0_lo : b0 * p ≤ x - 3 := Nat.div_mul_le_self (x - 3) p
    have hb0_hi : x - 3 < b0 * p + p := Nat.lt_div_mul_add (a := x - 3) hppos
    by_cases hb2 : b0 = 2
    · rw [hb2] at hb0_lo hb0_hi
      have ha : Reach M.properDivisors (x - p) := hcovM (x - p) (by omega) (by omega)
      have hb : Reach B.properDivisors 1 := reach_proper_ext hB hcovB (Or.inr (Or.inl rfl))
      simpa [one_mul, show x - p + p = x by omega] using
        reach_union_disj hdisjP ha (reach_scale hppos hb)
    · have hb_le : b0 ≤ SB - 3 := by
        have hhi' : 2 * x ≤ SM + SB * p := hhi
        have h1 : (SB - 3) * p + 3 * p = SB * p := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : (2 * p + 5) * (p - 1) ≤ SB * (p - 1) :=
          Nat.mul_le_mul_right (p - 1) (by omega)
        have h3 : (2 * p + 5) * (p - 1) + (2 * p + 5) = (2 * p + 5) * p := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        have h4 : SB * (p - 1) + SB = SB * p := by
          rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        have h5 : 4 * (p - 1) ≤ 2 * p * (p - 1) :=
          Nat.mul_le_mul_right (p - 1) (by omega)
        have h6 : (2 * p + 5) * (p - 1) = 2 * p * (p - 1) + 5 * (p - 1) := add_mul _ _ _
        have h7 : 6 * p ≤ SB * (p - 1) + 6 := by omega
        have h8 : SM + 6 * p ≤ SB * p + 6 := by omega
        exact Nat.le_of_mul_le_mul_right (by omega : b0 * p ≤ (SB - 3) * p) hppos
      have hb : Reach B.properDivisors b0 := by
        apply reach_proper_ext hB hcovB
        dsimp only [SB] at hb_le
        by_cases h0 : b0 = 0; · exact Or.inl h0
        by_cases h1 : b0 = 1; · exact Or.inr (Or.inl h1)
        have h3 : 3 ≤ b0 := by
          rcases lt_or_ge b0 3 with hlt | hge
          · interval_cases b0 <;> contradiction
          · exact hge
        exact Or.inr (Or.inr (Or.inl ⟨h3, hb_le⟩))
      have ha : Reach M.properDivisors (x - b0 * p) := hcovM (x - b0 * p) (by omega) (by omega)
      simpa [show x - b0 * p + b0 * p = x by omega] using
        reach_union_disj hdisjP ha (reach_scale hppos hb)
  have hMnot : M ∉ M.properDivisors ∪ B.properDivisors.image (· * p) := by
    simp only [Finset.mem_union, not_or]
    refine ⟨not_mem_properDivisors_self M, ?_⟩
    intro hmem
    exact Finset.disjoint_left.mp hdisj (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hmem
  have hins : insert M (M.properDivisors ∪ B.properDivisors.image (· * p)) =
      (B * p).properDivisors := by
    rw [hdecomp, divisors_eq_insert_proper (by omega), Finset.insert_union]
  rw [← hins]
  apply covers_insert hMnot hU
  rw [Finset.sum_union hdisjP,
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp.pos hab),
    ← Finset.sum_mul, mul_comm SB p]
  omega

/-- Lifting `Covers _ 3` across `p^e` when `2 * p + 5 ≤ S_M`. -/
private lemma covers3_mul_prime_pow_small {M p : ℕ}
    (hM : 1 < M) (hp : p.Prime) (hcop : p.Coprime M)
    (hcov : Covers M.properDivisors 3)
    (hsmall : 2 * p + 5 ≤ ∑ d ∈ M.properDivisors, d)
    (hMle : M ≤ 2 * ∑ d ∈ M.properDivisors, d) :
    ∀ e, 1 ≤ e → Covers (M * p ^ e).properDivisors 3 := by
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero =>
    have hd := properDivisors_mul_prime_pow_succ (e := 0) (by omega) hp hcop
    simp only [zero_add, pow_zero, mul_one, pow_one] at hd ⊢
    have h2S : 2 * ∑ d ∈ M.properDivisors, d ≤ p * ∑ d ∈ M.properDivisors, d :=
      Nat.mul_le_mul_right _ hp.two_le
    exact covers3_step_small hM hM hp hcov hcov hsmall le_rfl (by omega) hd.1 hd.2
  | succ k ih =>
    have hB : 1 < M * p ^ (k + 1) :=
      lt_of_lt_of_le hM (Nat.le_mul_of_pos_right M (pow_pos hp.pos (k + 1)))
    have hd := properDivisors_mul_prime_pow_succ (e := k + 1) (by omega) hp hcop
    have hpow : M * p ^ (k + 1 + 1) = M * p ^ (k + 1) * p := by rw [pow_succ, mul_assoc]
    rw [hpow] at hd ⊢
    have hSle : ∑ d ∈ M.properDivisors, d ≤ ∑ d ∈ (M * p ^ (k + 1)).properDivisors, d :=
      Finset.sum_le_sum_of_subset
        (properDivisors_subset_mul (by omega) (pow_pos hp.pos (k + 1)))
    have h2S : 2 * ∑ d ∈ M.properDivisors, d ≤ p * ∑ d ∈ (M * p ^ (k + 1)).properDivisors, d :=
      Nat.mul_le_mul hp.two_le hSle
    exact covers3_step_small hM hB hp hcov ih hsmall hSle (by omega) hd.1 hd.2

private lemma reach_div_of_not_gap {M : ℕ} (hM : 1 < M) (hcov : Covers M.properDivisors 3)
    (hdef : ∑ d ∈ M.properDivisors, d < M) (hSM : 5 ≤ ∑ d ∈ M.properDivisors, d)
    {v : ℕ} (hle : v ≤ M + ∑ d ∈ M.properDivisors, d)
    (h1 : v ≠ 2) (h2 : v ≠ (∑ d ∈ M.properDivisors, d) - 2)
    (h3 : v ≤ ∑ d ∈ M.properDivisors, d ∨ M ≤ v)
    (h4 : v ≠ M + 2) (h5 : v ≠ M + (∑ d ∈ M.properDivisors, d) - 2) :
    Reach M.divisors v := by
  set SM := ∑ d ∈ M.properDivisors, d
  apply reach_div_ext hM hcov
  rcases h3 with hlo | hhi
  · left
    by_cases hv0 : v = 0; · exact Or.inl hv0
    by_cases hv1 : v = 1; · exact Or.inr (Or.inl hv1)
    by_cases hvhi : v ≤ SM - 3; · exact Or.inr (Or.inr (Or.inl ⟨by omega, hvhi⟩))
    by_cases hvm1 : v = SM - 1; · exact Or.inr (Or.inr (Or.inr (Or.inl hvm1)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · right
    refine ⟨hhi, ?_⟩
    by_cases hv0 : v - M = 0; · exact Or.inl hv0
    by_cases hv1 : v - M = 1; · exact Or.inr (Or.inl hv1)
    by_cases hvhi : v - M ≤ SM - 3; · exact Or.inr (Or.inr (Or.inl ⟨by omega, hvhi⟩))
    by_cases hvm1 : v - M = SM - 1; · exact Or.inr (Or.inr (Or.inr (Or.inl hvm1)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

private lemma covers3_mid_arith {M SM SB p x : ℕ}
    (hp : 2 ≤ p) (hdef : SM < M) (hlo_p : M - SM + 5 ≤ p) (hhi_p : p + 2 ≤ SM)
    (hp_ne4 : p + 4 ≠ SM) (h2p : 2 * p + 5 ≤ M + SM) (hM_ratio : 10 * M ≤ 11 * SM)
    (hSM_ge : 100 ≤ SM) (hM_odd : Odd M) (hSle : SM ≤ SB)
    (hlo : 3 ≤ x) (hhi : 2 * x ≤ M + SM + SB * p) :
    ∃ b, (b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ SB - 3)) ∧ b * p ≤ x ∧
      let v := x - b * p
      v ≤ M + SM ∧ v ≠ 2 ∧ v ≠ SM - 2 ∧ (v ≤ SM ∨ M ≤ v) ∧ v ≠ M + 2 ∧ v ≠ M + SM - 2 := by
  obtain ⟨kM, hkM⟩ := hM_odd
  obtain ⟨b0, r, hx, hr_lt⟩ : ∃ b0 r, x = b0 * p + r ∧ r < p :=
    ⟨x / p, x % p, (Nat.div_add_mod' x p).symm, Nat.mod_lt x (by omega)⟩
  have hb0_le : b0 ≤ SB - 3 := by
    have hp6 : 6 ≤ p := by omega
    have h1 : (SB - 6) * 6 ≤ (SB - 6) * p := Nat.mul_le_mul_left (SB - 6) hp6
    have h2 : (SB - 6) * p + 6 * p = SB * p := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : (SB - 3) * p + 3 * p = SB * p := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    exact Nat.le_of_mul_le_mul_right (by omega : b0 * p ≤ (SB - 3) * p) (by omega)
  match b0 with
  | 0 =>
    simp only [zero_mul, zero_add] at hx
    refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inl (by omega), by omega, by omega⟩
  | 1 =>
    simp only [one_mul] at hx
    by_cases hr2 : r = 2
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inl (by omega), by omega, by omega⟩
    · refine ⟨1, Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega, Or.inl (by omega), by omega, by omega⟩
  | 2 =>
    by_cases g1 : p + r = SM - 2
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inr (by omega), by omega, by omega⟩
    by_cases g2 : SM < p + r ∧ p + r < M
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inr (by omega), by omega, by omega⟩
    by_cases g3 : p + r = M + 2
    · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inr (by omega), by omega, by omega⟩
    · refine ⟨1, Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
      by_cases hle : p + r ≤ SM
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  | 3 =>
    by_cases hr2 : r ≠ 2
    · refine ⟨3, Or.inr (Or.inr ⟨le_rfl, hb0_le⟩), by omega, by omega, by omega, by omega, Or.inl (by omega), by omega, by omega⟩
    · have hr2' : r = 2 := by omega
      subst hr2'
      by_cases g1 : 2 * p + 2 = SM - 2
      · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inr (by omega), by omega, by omega⟩
      by_cases g2 : SM < 2 * p + 2 ∧ 2 * p + 2 < M
      · refine ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega, Or.inr (by omega), by omega, by omega⟩
      · refine ⟨1, Or.inr (Or.inl rfl), by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
        by_cases hle : 2 * p + 2 ≤ SM
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
  | k + 4 =>
    by_cases hr2 : r ≠ 2
    · refine ⟨k + 4, Or.inr (Or.inr ⟨by omega, hb0_le⟩), by omega, by omega, by omega, by omega,
        Or.inl (by omega), by omega, by omega⟩
    · have hsub : x - (k + 3) * p = p + 2 := by
        have : (k + 4) * p = (k + 3) * p + p := by ring
        omega
      refine ⟨k + 3, Or.inr (Or.inr ⟨by omega, by omega⟩), ?_, ?_, ?_, ?_, Or.inl ?_, ?_, ?_⟩
      · have : (k + 3) * p + p = (k + 4) * p := by ring
        omega
      · rw [hsub]; omega
      · rw [hsub]; omega
      · rw [hsub]; omega
      · rw [hsub]; omega
      · rw [hsub]; omega
      · rw [hsub]; omega

/-- One step for `Covers _ 3` using full `M.divisors` when `M - S_M + 5 ≤ p ≤ S_M - 2`,
`p + 4 ≠ S_M`, `2 * p + 5 ≤ M + S_M`, `10 * M ≤ 11 * S_M`, `100 ≤ S_M`, and `Odd M`. -/
private lemma covers3_step_mid {M B p : ℕ}
    (hM : 1 < M) (hB : 1 < B) (hp : p.Prime)
    (hcovM : Covers M.properDivisors 3)
    (hcovB : Covers B.properDivisors 3)
    (hdef : ∑ d ∈ M.properDivisors, d < M)
    (hlo_p : M - (∑ d ∈ M.properDivisors, d) + 5 ≤ p)
    (hhi_p : p + 2 ≤ ∑ d ∈ M.properDivisors, d)
    (hp_ne4 : p + 4 ≠ ∑ d ∈ M.properDivisors, d)
    (h2p : 2 * p + 5 ≤ M + ∑ d ∈ M.properDivisors, d)
    (hM_ratio : 10 * M ≤ 11 * ∑ d ∈ M.properDivisors, d)
    (hSM_ge : 100 ≤ ∑ d ∈ M.properDivisors, d)
    (hM_odd : Odd M)
    (hSle : ∑ d ∈ M.properDivisors, d ≤ ∑ d ∈ B.properDivisors, d)
    (hdecomp : (B * p).properDivisors = M.divisors ∪ B.properDivisors.image (· * p))
    (hdisj : Disjoint M.divisors (B.properDivisors.image (· * p))) :
    Covers (B * p).properDivisors 3 := by
  rw [hdecomp]
  apply covers_of_half
  intro x hlo hhi
  have hsumM : ∑ d ∈ M.divisors, d = M + ∑ d ∈ M.properDivisors, d := by
    rw [divisors_eq_insert_proper (by omega), Finset.sum_insert (not_mem_properDivisors_self M)]
  rw [Finset.sum_union hdisj, hsumM,
    Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp.pos hab),
    ← Finset.sum_mul] at hhi
  obtain ⟨b, hb, hle, hva, h1, h2, h3, h4, h5⟩ :=
    covers3_mid_arith hp.two_le hdef hlo_p hhi_p hp_ne4 h2p hM_ratio hSM_ge hM_odd hSle hlo hhi
  have hrb : Reach B.properDivisors b := by
    apply reach_proper_ext hB hcovB
    rcases hb with rfl | rfl | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl h))
  have hra : Reach M.divisors (x - b * p) :=
    reach_div_of_not_gap hM hcovM hdef (by omega) hva h1 h2 h3 h4 h5
  simpa [show x - b * p + b * p = x by omega] using
    reach_union_disj hdisj hra (reach_scale hp.pos hrb)

/-- Lifting `Covers _ 3` across `p^e` in the mid regime. -/
private lemma covers3_mul_prime_pow_mid {M p : ℕ}
    (hM : 1 < M) (hp : p.Prime) (hcop : p.Coprime M)
    (hcov : Covers M.properDivisors 3)
    (hdef : ∑ d ∈ M.properDivisors, d < M)
    (hlo_p : M - (∑ d ∈ M.properDivisors, d) + 5 ≤ p)
    (hhi_p : p + 2 ≤ ∑ d ∈ M.properDivisors, d)
    (hp_ne4 : p + 4 ≠ ∑ d ∈ M.properDivisors, d)
    (h2p : 2 * p + 5 ≤ M + ∑ d ∈ M.properDivisors, d)
    (hM_ratio : 10 * M ≤ 11 * ∑ d ∈ M.properDivisors, d)
    (hSM_ge : 100 ≤ ∑ d ∈ M.properDivisors, d)
    (hM_odd : Odd M) :
    ∀ e, 1 ≤ e → Covers (M * p ^ e).properDivisors 3 := by
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero =>
    have hd := properDivisors_mul_prime_pow_succ (e := 0) (by omega) hp hcop
    simp only [zero_add, pow_zero, mul_one, pow_one] at hd ⊢
    exact covers3_step_mid hM hM hp hcov hcov hdef hlo_p hhi_p hp_ne4 h2p hM_ratio hSM_ge hM_odd
      le_rfl hd.1 hd.2
  | succ k ih =>
    have hB : 1 < M * p ^ (k + 1) :=
      lt_of_lt_of_le hM (Nat.le_mul_of_pos_right M (pow_pos hp.pos (k + 1)))
    have hd := properDivisors_mul_prime_pow_succ (e := k + 1) (by omega) hp hcop
    have hpow : M * p ^ (k + 1 + 1) = M * p ^ (k + 1) * p := by rw [pow_succ, mul_assoc]
    rw [hpow] at hd ⊢
    have hSle : ∑ d ∈ M.properDivisors, d ≤ ∑ d ∈ (M * p ^ (k + 1)).properDivisors, d :=
      Finset.sum_le_sum_of_subset
        (properDivisors_subset_mul (by omega) (pow_pos hp.pos (k + 1)))
    exact covers3_step_mid hM hB hp hcov ih hdef hlo_p hhi_p hp_ne4 h2p hM_ratio hSM_ge hM_odd
      hSle hd.1 hd.2

/-- General-`L` step: if `Q0.properDivisors ⊆ Q.divisors`, `Covers Q0.properDivisors LQ`,
`Covers B.properDivisors L` (`L ≤ LQ`), `LQ * p + 2 * LQ ≤ S_{Q0} + 1`, and
`sigma 1 Q + 2 * L * p ≤ p * S_B + 2 * LQ`, then `Covers (B * p).properDivisors L`! -/
private lemma coversL_step {Q0 Q B p L LQ : ℕ}
    (hp : p.Prime)
    (hLLQ : L ≤ LQ) (hLpos : 1 ≤ L)
    (hQ0sub : Q0.properDivisors ⊆ Q.divisors)
    (hcovQ0 : Covers Q0.properDivisors LQ)
    (hcovB : Covers B.properDivisors L)
    (hstepQ0 : LQ * p + 2 * LQ ≤ (∑ d ∈ Q0.properDivisors, d) + 1)
    (hSB : 2 * LQ ≤ ∑ d ∈ B.properDivisors, d)
    (hQle : (∑ d ∈ Q.divisors, d) + 2 * L * p ≤
      p * (∑ d ∈ B.properDivisors, d) + 2 * LQ)
    (hBsub : B.properDivisors ⊆ (B * p).properDivisors)
    (hdecomp : (B * p).properDivisors = Q.divisors ∪ B.properDivisors.image (· * p))
    (hdisj : Disjoint Q.divisors (B.properDivisors.image (· * p))) :
    Covers (B * p).properDivisors L := by
  have hdisjP : Disjoint Q0.properDivisors (B.properDivisors.image (· * p)) :=
    Disjoint.mono_left hQ0sub hdisj
  set SQ0 := ∑ d ∈ Q0.properDivisors, d
  set SB := ∑ d ∈ B.properDivisors, d
  have hsum_bp : ∑ d ∈ (B * p).properDivisors, d = (∑ d ∈ Q.divisors, d) + p * SB := by
    rw [hdecomp, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hp.pos hab),
      ← Finset.sum_mul, mul_comm]
  apply covers_of_half
  intro x hlo hhi
  by_cases hxsmall : x ≤ LQ
  · exact reach_mono hBsub (hcovB x hlo (by omega))
  · have hxge : LQ ≤ x := by omega
    have hUsub : Q0.properDivisors ∪ B.properDivisors.image (· * p) ⊆ (B * p).properDivisors := by
      rw [hdecomp]
      exact union_subset_union_left hQ0sub
    apply reach_mono hUsub
    have hppos : 0 < p := hp.pos
    have hp2 : 2 ≤ p := hp.two_le
    set b0 := (x - LQ) / p
    have hb0_lo : b0 * p ≤ x - LQ := Nat.div_mul_le_self (x - LQ) p
    have hb0_hi : x - LQ < b0 * p + p := Nat.lt_div_mul_add (a := x - LQ) hppos
    by_cases hb_lt : b0 < LQ
    · have ha : Reach Q0.properDivisors x := by
        apply hcovQ0 x hxge
        have : b0 + 1 ≤ LQ := hb_lt
        have : b0 * p + p ≤ LQ * p := by simpa [add_mul, one_mul] using Nat.mul_le_mul_right p this
        omega
      simpa using reach_union_disj hdisjP ha (reach_scale hppos (reach_zero B.properDivisors))
    · have hb_le : b0 ≤ SB - L := by
        have h2x : 2 * x ≤ (∑ d ∈ Q.divisors, d) + p * SB := by omega
        have hmul : (SB - L) * p + L * p = SB * p := by
          rw [← add_mul, Nat.sub_add_cancel (by omega)]
        have hcomm : p * SB = SB * p := mul_comm p SB
        have h2Lp : 2 * L * p = 2 * (L * p) := mul_assoc 2 L p
        exact Nat.le_of_mul_le_mul_right (by omega : b0 * p ≤ (SB - L) * p) hppos
      have hb : Reach B.properDivisors b0 := hcovB b0 (by omega) hb_le
      have ha : Reach Q0.properDivisors (x - b0 * p) := by
        apply hcovQ0 (x - b0 * p) (by omega)
        have : p ≤ LQ * p := Nat.le_mul_of_pos_left p (by omega)
        omega
      simpa [show x - b0 * p + b0 * p = x by omega] using
        reach_union_disj hdisjP ha (reach_scale hppos hb)

/-- Lifting `Covers _ L` across `p^e` for a fresh prime `p`. -/
private lemma coversL_mul_prime_pow {M p L : ℕ}
    (hM : 0 < M) (hp : p.Prime) (hcop : p.Coprime M) (hLpos : 1 ≤ L)
    (hcov : Covers M.properDivisors L)
    (hstep : L * p + 2 * L ≤ (∑ d ∈ M.properDivisors, d) + 1)
    (hMle : M + (∑ d ∈ M.properDivisors, d) + 2 * L * p ≤
      p * (∑ d ∈ M.properDivisors, d) + 2 * L) :
    ∀ e, 1 ≤ e → Covers (M * p ^ e).properDivisors L := by
  intro e he
  have hsumM : ∑ d ∈ M.divisors, d = M + ∑ d ∈ M.properDivisors, d := by
    rw [divisors_eq_insert_proper hM, Finset.sum_insert (not_mem_properDivisors_self M)]
  have h2L : 2 * L ≤ ∑ d ∈ M.properDivisors, d := by
    have : 2 * L ≤ L * p := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left L hp.two_le
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero =>
    have hd := properDivisors_mul_prime_pow_succ (e := 0) hM hp hcop
    simp only [zero_add, pow_zero, mul_one, pow_one] at hd ⊢
    exact coversL_step hp le_rfl hLpos Nat.properDivisors_subset_divisors hcov hcov hstep
      h2L (by omega) (properDivisors_subset_mul hM hp.pos) hd.1 hd.2
  | succ k ih =>
    have hB : 0 < M * p ^ (k + 1) := Nat.mul_pos hM (pow_pos hp.pos (k + 1))
    have hd := properDivisors_mul_prime_pow_succ (e := k + 1) hM hp hcop
    have hpow : M * p ^ (k + 1 + 1) = M * p ^ (k + 1) * p := by rw [pow_succ, mul_assoc]
    rw [hpow] at hd ⊢
    have hSle : ∑ d ∈ M.properDivisors, d ≤ ∑ d ∈ (M * p ^ (k + 1)).properDivisors, d :=
      Finset.sum_le_sum_of_subset
        (properDivisors_subset_mul hM (pow_pos hp.pos (k + 1)))
    have hpSle : p * ∑ d ∈ M.properDivisors, d ≤
        p * ∑ d ∈ (M * p ^ (k + 1)).properDivisors, d := Nat.mul_le_mul_left p hSle
    exact coversL_step hp le_rfl hLpos Nat.properDivisors_subset_divisors hcov ih hstep
      (by omega) (by omega) (properDivisors_subset_mul hB hp.pos) hd.1 hd.2

/-- Lifting `Covers _ L` for an already-present prime `p` (`Q * p^1 → Q * p^e`) using ANY
divisor `Q0 ∣ Q` with `Covers Q0.properDivisors LQ`! -/
private lemma coversL_mul_prime_existing {Q0 Q p L LQ : ℕ}
    (_hQ0 : 0 < Q0) (hQ : 0 < Q) (hQ0dvd : Q0 ∣ Q)
    (hp : p.Prime) (hcop : p.Coprime Q)
    (hLLQ : L ≤ LQ) (hLpos : 1 ≤ L)
    (hcovQ0 : Covers Q0.properDivisors LQ)
    (hcov1 : Covers (Q * p).properDivisors L)
    (hstepQ0 : LQ * p + 2 * LQ ≤ (∑ d ∈ Q0.properDivisors, d) + 1)
    (hQle : (∑ d ∈ Q.divisors, d) + 2 * L * p ≤
      p * (∑ d ∈ (Q * p).properDivisors, d) + 2 * LQ) :
    ∀ e, 1 ≤ e → Covers (Q * p ^ e).properDivisors L := by
  have hQ0sub : Q0.properDivisors ⊆ Q.divisors := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    exact Nat.mem_divisors.mpr ⟨hd.1.trans hQ0dvd, hQ.ne'⟩
  have hQ0_le_Qp : ∑ d ∈ Q0.properDivisors, d ≤ ∑ d ∈ (Q * p).properDivisors, d := by
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rw [Nat.mem_properDivisors] at hd ⊢
    exact ⟨(hd.1.trans hQ0dvd).trans (dvd_mul_right Q p),
      lt_of_lt_of_le hd.2 ((Nat.le_of_dvd hQ hQ0dvd).trans (Nat.le_mul_of_pos_right Q hp.pos))⟩
  have h2LQ : 2 * LQ ≤ ∑ d ∈ (Q * p).properDivisors, d := by
    have : 2 * LQ ≤ LQ * p := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left LQ hp.two_le
    omega
  intro e he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' he
  clear he
  induction k with
  | zero => simpa using hcov1
  | succ k ih =>
    have hB : 0 < Q * p ^ (k + 1) := Nat.mul_pos hQ (pow_pos hp.pos (k + 1))
    have hd := properDivisors_mul_prime_pow_succ (e := k + 1) hQ hp hcop
    have hpow : Q * p ^ (k + 1 + 1) = Q * p ^ (k + 1) * p := by rw [pow_succ, mul_assoc]
    rw [hpow] at hd ⊢
    have hSle1 : ∑ d ∈ (Q * p).properDivisors, d ≤ ∑ d ∈ (Q * p ^ (k + 1)).properDivisors, d := by
      have hpow' : Q * p ^ (k + 1) = Q * p * p ^ k := by rw [pow_succ', mul_assoc]
      rw [hpow']
      exact Finset.sum_le_sum_of_subset
        (properDivisors_subset_mul (Nat.mul_pos hQ hp.pos) (pow_pos hp.pos k))
    have hpSle : p * ∑ d ∈ (Q * p).properDivisors, d ≤
        p * ∑ d ∈ (Q * p ^ (k + 1)).properDivisors, d := Nat.mul_le_mul_left p hSle1
    exact coversL_step hp hLLQ hLpos hQ0sub hcovQ0 ih hstepQ0
      (by omega) (by omega) (properDivisors_subset_mul hB hp.pos) hd.1 hd.2

/- ### Part 4: Arithmetic and abundancy bounds for `315`-multiples -/

private lemma sigma_ge_self {m : ℕ} (hm : 0 < m) : m ≤ sigma 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private lemma sigma_315 : sigma 1 315 = 624 := by
  rw [sigma_one_apply]
  exact sum_divisors_315

private lemma sigma_ge_of_315_mul {u : ℕ} (hu : 0 < u) (hcop : (315 : ℕ).Coprime u) :
    624 * u ≤ sigma 1 (315 * u) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_315]
  exact Nat.mul_le_mul_left 624 (sigma_ge_self hu)

private lemma sum_properDivisors_ge_of_315_mul {u : ℕ} (hu : 0 < u) (hcop : (315 : ℕ).Coprime u) :
    309 * u ≤ ∑ d ∈ (315 * u).properDivisors, d := by
  rw [sum_properDivisors_eq (Nat.mul_pos (by omega) hu)]
  have h := sigma_ge_of_315_mul hu hcop
  omega

private lemma six_dvd_deficiency {u : ℕ} (_hu : 0 < u) (hcop : (315 : ℕ).Coprime u)
    (hdef : (315 * u).Deficient) :
    sigma 1 (315 * u) + 6 ≤ 2 * (315 * u) := by
  have hlt : sigma 1 (315 * u) < 2 * (315 * u) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change (∑ d ∈ (315 * u).properDivisors, d) < 315 * u at hdef
    omega
  have hsig : sigma 1 (315 * u) = 624 * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_315]
  have h6sig : 6 ∣ sigma 1 (315 * u) := by
    rw [hsig]
    exact dvd_mul_of_dvd_left (by decide : 6 ∣ 624) _
  have h6m : 6 ∣ 2 * (315 * u) := by
    refine ⟨105 * u, ?_⟩
    ring
  obtain ⟨a, ha⟩ := h6sig
  obtain ⟨b, hb⟩ := h6m
  omega

private lemma excess_mod_twelve {u : ℕ} (_hu : 0 < u) (hodd : Odd (315 * u))
    (hcop : (315 : ℕ).Coprime u) (hab : (315 * u).Abundant) :
    (sigma 1 (315 * u) - 2 * (315 * u)) % 12 = 6 ∧
    6 ≤ sigma 1 (315 * u) - 2 * (315 * u) := by
  have hgt : 2 * (315 * u) < sigma 1 (315 * u) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  have hsig : sigma 1 (315 * u) = 624 * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_315]
  have h12sig : sigma 1 (315 * u) % 12 = 0 := by
    rw [hsig]; omega
  obtain ⟨k, hk⟩ := hodd
  have h2m : (2 * (315 * u)) % 12 = 6 := by
    have h3 : (315 * u) % 3 = 0 := by omega
    have h2 : (315 * u) % 2 = 1 := by omega
    omega
  omega

private lemma sigma_prime_pow_lt {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hgeom : (∑ i ∈ Finset.range (e + 1), p ^ i) * (p - 1) + 1 = p ^ (e + 1) := by
    induction e with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, pow_succ p (k + 1)]
      have h1 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * p := by
        rw [← mul_add_one, Nat.sub_add_cancel hp1]
      omega
  rw [pow_succ] at hgeom
  omega

private lemma sigma_prime_pow_ge_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ (e - 1) ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsub : ({e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have hne : e - 1 ≠ e := by omega
  calc (p + 1) * p ^ (e - 1)
      = p ^ (e - 1) + p ^ e := by
        have he' : p ^ e = p ^ (e - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel he]
        rw [he']; ring
    _ = ∑ i ∈ ({e - 1, e} : Finset ℕ), p ^ i := by rw [Finset.sum_pair hne]
    _ ≤ ∑ i ∈ Finset.range (e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub

private lemma sigma_prime_pow_ge_two {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (e - 2) ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsub : ({e - 2, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h1 : e - 2 ∉ ({e - 1, e} : Finset ℕ) := by simp; omega
  have h2 : e - 1 ≠ e := by omega
  calc (p ^ 2 + p + 1) * p ^ (e - 2)
      = p ^ (e - 2) + p ^ (e - 1) + p ^ e := by
        have ha : p ^ (e - 1) = p ^ (e - 2) * p := by
          rw [← pow_succ, show e - 2 + 1 = e - 1 by omega]
        have hb : p ^ e = p ^ (e - 2) * p ^ 2 := by
          rw [← pow_add, Nat.sub_add_cancel he]
        rw [ha, hb]; ring
    _ = ∑ i ∈ ({e - 2, e - 1, e} : Finset ℕ), p ^ i := by
        rw [Finset.sum_insert h1, Finset.sum_pair h2]; ring
    _ ≤ ∑ i ∈ Finset.range (e + 1), p ^ i := Finset.sum_le_sum_of_subset hsub

/-- From `m3` deficient with `315 ∣ m3`, `n = m3 * p4^a4` abundant implies `3 * p4 < m3`. -/
private lemma three_mul_p4_lt_m3 {u p4 a4 : ℕ}
    (hu : 0 < u) (hcop315 : (315 : ℕ).Coprime u)
    (hp4 : p4.Prime) (hcop4 : (315 * u).Coprime (p4 ^ a4))
    (hdef : (315 * u).Deficient) (hab : (315 * u * p4 ^ a4).Abundant) :
    3 * p4 < 315 * u := by
  set m := 315 * u
  have h6 : sigma 1 m + 6 ≤ 2 * m := six_dvd_deficiency hu hcop315 hdef
  have hgt : 2 * (m * p4 ^ a4) < sigma 1 (m * p4 ^ a4) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop4] at hgt
  have hsig4 : sigma 1 (p4 ^ a4) * (p4 - 1) < p4 ^ a4 * p4 := sigma_prime_pow_lt hp4
  have hlt1 : 2 * m * p4 ^ a4 * (p4 - 1) < sigma 1 m * (p4 ^ a4 * p4) := by
    calc 2 * m * p4 ^ a4 * (p4 - 1)
        = 2 * (m * p4 ^ a4) * (p4 - 1) := by ring
      _ < sigma 1 m * sigma 1 (p4 ^ a4) * (p4 - 1) :=
          Nat.mul_lt_mul_of_pos_right hgt (Nat.sub_pos_of_lt hp4.one_lt)
      _ = sigma 1 m * (sigma 1 (p4 ^ a4) * (p4 - 1)) := by ring
      _ ≤ sigma 1 m * (p4 ^ a4 * p4) := Nat.mul_le_mul_left _ hsig4.le
  have hpow_pos : 0 < p4 ^ a4 := pow_pos hp4.pos a4
  have hlt2 : 2 * m * (p4 - 1) < sigma 1 m * p4 := by
    have h1 : p4 ^ a4 * (2 * m * (p4 - 1)) < p4 ^ a4 * (sigma 1 m * p4) := by
      linarith
    exact (mul_lt_mul_iff_right₀ hpow_pos).mp h1
  have hp4_1 : 1 ≤ p4 := hp4.one_lt.le
  have h2 : 2 * m * (p4 - 1) + 2 * m = 2 * m * p4 := by
    rw [← mul_add_one, Nat.sub_add_cancel hp4_1]
  have h3 : sigma 1 m * p4 + 6 * p4 ≤ 2 * m * p4 := by
    have := Nat.mul_le_mul_right p4 h6
    linarith
  omega

/-- From `m2` deficient with `315 ∣ m2`, `n = m2 * p3^a3 * p4^a4` abundant with `p3 < p4`
implies `3 * p3 < 2 * m2`. -/
private lemma three_mul_p3_lt_two_m2 {u p3 a3 p4 a4 : ℕ}
    (hu : 0 < u) (hcop315 : (315 : ℕ).Coprime u)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp34 : p3 < p4)
    (hcop3 : (315 * u).Coprime (p3 ^ a3))
    (hcop4 : (315 * u * p3 ^ a3).Coprime (p4 ^ a4))
    (hdef : (315 * u).Deficient) (hab : (315 * u * p3 ^ a3 * p4 ^ a4).Abundant) :
    3 * p3 < 2 * (315 * u) := by
  set m := 315 * u
  have h6 : sigma 1 m + 6 ≤ 2 * m := six_dvd_deficiency hu hcop315 hdef
  have hgt : 2 * (m * p3 ^ a3 * p4 ^ a4) < sigma 1 (m * p3 ^ a3 * p4 ^ a4) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop4,
    isMultiplicative_sigma.map_mul_of_coprime hcop3] at hgt
  have hs3 : sigma 1 (p3 ^ a3) * (p3 - 1) < p3 ^ a3 * p3 := sigma_prime_pow_lt hp3
  have hs4 : sigma 1 (p4 ^ a4) * (p4 - 1) < p4 ^ a4 * p4 := sigma_prime_pow_lt hp4
  have hp3_1 : 1 ≤ p3 := hp3.one_lt.le
  have hp4_1 : 1 ≤ p4 := hp4.one_lt.le
  have hpos34 : 0 < (p3 - 1) * (p4 - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt hp3.one_lt) (Nat.sub_pos_of_lt hp4.one_lt)
  have hmul : 2 * (m * p3 ^ a3 * p4 ^ a4) * ((p3 - 1) * (p4 - 1)) <
      sigma 1 m * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
    calc 2 * (m * p3 ^ a3 * p4 ^ a4) * ((p3 - 1) * (p4 - 1))
        < sigma 1 m * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * ((p3 - 1) * (p4 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hgt hpos34
      _ = sigma 1 m * (sigma 1 (p3 ^ a3) * (p3 - 1)) * (sigma 1 (p4 ^ a4) * (p4 - 1)) := by ring
      _ ≤ sigma 1 m * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hs3.le) hs4.le
  have hpow_pos : 0 < p3 ^ a3 * p4 ^ a4 := Nat.mul_pos (pow_pos hp3.pos a3) (pow_pos hp4.pos a4)
  have hcore : 2 * m * (p3 - 1) * (p4 - 1) < sigma 1 m * p3 * p4 := by
    have h1 : (p3 ^ a3 * p4 ^ a4) * (2 * m * (p3 - 1) * (p4 - 1)) <
        (p3 ^ a3 * p4 ^ a4) * (sigma 1 m * p3 * p4) := by linarith
    exact (mul_lt_mul_iff_right₀ hpow_pos).mp h1
  -- Since p3 < p4, p4 * (p3 - 1) ≤ (p4 - 1) * p3, so 2*m*(p3-1)^2 * p4 ≤ 2*m*(p3-1)*(p4-1)*p3 < sigma 1 m * p3^2 * p4
  have hratio : p4 * (p3 - 1) ≤ (p4 - 1) * p3 := by
    have h1 : p4 * (p3 - 1) + p4 = p4 * p3 := by rw [← mul_add_one, Nat.sub_add_cancel hp3_1]
    have h2 : (p4 - 1) * p3 + p3 = p4 * p3 := by rw [← add_one_mul, Nat.sub_add_cancel hp4_1]
    omega
  have hsq : 2 * m * (p3 - 1) * (p3 - 1) < sigma 1 m * p3 * p3 := by
    have hstep1 : p4 * (2 * m * (p3 - 1) * (p3 - 1)) ≤ p3 * (2 * m * (p3 - 1) * (p4 - 1)) := by
      calc p4 * (2 * m * (p3 - 1) * (p3 - 1))
          = 2 * m * (p3 - 1) * (p4 * (p3 - 1)) := by ring
        _ ≤ 2 * m * (p3 - 1) * ((p4 - 1) * p3) := Nat.mul_le_mul_left _ hratio
        _ = p3 * (2 * m * (p3 - 1) * (p4 - 1)) := by ring
    have hstep2 : p3 * (2 * m * (p3 - 1) * (p4 - 1)) < p4 * (sigma 1 m * p3 * p3) := by
      have := Nat.mul_lt_mul_of_pos_left hcore hp3.pos
      linarith
    exact (mul_lt_mul_iff_right₀ hp4.pos).mp (hstep1.trans_lt hstep2)
  have hexp : (p3 - 1) * (p3 - 1) + 2 * p3 = p3 * p3 + 1 := by
    zify [hp3_1]; ring
  have h1 : 2 * m * (p3 - 1) * (p3 - 1) + 4 * m * p3 = 2 * m * (p3 * p3) + 2 * m := by
    have := congr_arg (2 * m * ·) hexp
    linarith
  have h2 : sigma 1 m * p3 * p3 + 6 * (p3 * p3) ≤ 2 * m * (p3 * p3) := by
    have := Nat.mul_le_mul_right (p3 * p3) h6
    linarith
  have h4 : p3 * (6 * p3) < p3 * (4 * m) := by linarith
  have h5 : 6 * p3 < 4 * m := (mul_lt_mul_iff_right₀ hp3.pos).mp h4
  omega

/-- General 4-prime abundancy upper bound inequality:
`105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4`. -/
private lemma four_prime_abundancy_ineq {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h107 : 107 ≤ p1)
    (hab : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant) :
    105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4 := by
  have hcop315_p (q : ℕ) (hq : q.Prime) (hge : 107 ≤ q) : (315 : ℕ).Coprime q := by
    refine (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    have h3 : q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 7 := by
      have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by decide
      rw [h315] at hdvd
      rcases hq.dvd_mul.mp hdvd with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h2 | h5
        · rcases hq.dvd_mul.mp h2 with h3 | h3
          · exact Or.inl h3
          · exact Or.inl h3
        · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr h7)
    rcases h3 with h | h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega
  have hc1 : (315 : ℕ).Coprime (p1 ^ a1) := (hcop315_p p1 hp1 h107).pow_right a1
  have hc2 : (315 * p1 ^ a1).Coprime (p2 ^ a2) := by
    apply Nat.Coprime.mul_left
    · exact (hcop315_p p2 hp2 (by omega)).pow_right a2
    · exact ((hp1.coprime_iff_not_dvd.mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h; omega)).pow_left a1).pow_right a2
  have hc3 : (315 * p1 ^ a1 * p2 ^ a2).Coprime (p3 ^ a3) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact (hcop315_p p3 hp3 (by omega)).pow_right a3
      · exact ((hp1.coprime_iff_not_dvd.mpr (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp1 hp3).mp h; omega)).pow_left a1).pow_right a3
    · exact ((hp2.coprime_iff_not_dvd.mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp2 hp3).mp h; omega)).pow_left a2).pow_right a3
  have hc4 : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).Coprime (p4 ^ a4) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact (hcop315_p p4 hp4 (by omega)).pow_right a4
        · exact ((hp1.coprime_iff_not_dvd.mpr (fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hp1 hp4).mp h; omega)).pow_left a1).pow_right a4
      · exact ((hp2.coprime_iff_not_dvd.mpr (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp2 hp4).mp h; omega)).pow_left a2).pow_right a4
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h; omega)).pow_left a3).pow_right a4
  have hgt : 2 * (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigma 1 (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  rw [isMultiplicative_sigma.map_mul_of_coprime hc4,
    isMultiplicative_sigma.map_mul_of_coprime hc3,
    isMultiplicative_sigma.map_mul_of_coprime hc2,
    isMultiplicative_sigma.map_mul_of_coprime hc1, sigma_315] at hgt
  have hs1 := sigma_prime_pow_lt (e := a1) hp1
  have hs2 := sigma_prime_pow_lt (e := a2) hp2
  have hs3 := sigma_prime_pow_lt (e := a3) hp3
  have hs4 := sigma_prime_pow_lt (e := a4) hp4
  have hd_pos : 0 < (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    repeat' apply Nat.mul_pos
    all_goals omega
  have hprod : 2 * (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
      ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      624 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
    calc 2 * (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
          ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))
        < 624 * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) *
          ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) :=
          Nat.mul_lt_mul_of_pos_right hgt hd_pos
      _ = 624 * (sigma 1 (p1 ^ a1) * (p1 - 1)) * (sigma 1 (p2 ^ a2) * (p2 - 1)) *
          (sigma 1 (p3 ^ a3) * (p3 - 1)) * (sigma 1 (p4 ^ a4) * (p4 - 1)) := by ring
      _ ≤ 624 * (p1 ^ a1 * p1) * (p2 ^ a2 * p2) * (p3 ^ a3 * p3) * (p4 ^ a4 * p4) := by
          gcongr
  have hpow_pos : 0 < 6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    have h1 := pow_pos hp1.pos a1
    have h2 := pow_pos hp2.pos a2
    have h3 := pow_pos hp3.pos a3
    have h4 := pow_pos hp4.pos a4
    exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4)
  have hcancel : (6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
      (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      (6 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (104 * p1 * p2 * p3 * p4) := by
    linarith
  exact (mul_lt_mul_iff_right₀ hpow_pos).mp hcancel

/-- Monotonicity helper: if `2 ≤ b ≤ p`, then `b / (b - 1) ≥ p / (p - 1)` in cross-multiplied ℕ. -/
private lemma ratio_mono {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    p * (b - 1) ≤ b * (p - 1) := by
  have hb1 : 1 ≤ b := by omega
  have hp1 : 1 ≤ p := by omega
  zify [hb1, hp1]
  linarith

private lemma four_prime_bound_eval {p1 p2 p3 p4 b1 b2 b3 b4 : ℕ}
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (hb1 : 2 ≤ b1) (h1 : b1 ≤ p1)
    (hb2 : 2 ≤ b2) (h2 : b2 ≤ p2)
    (hb3 : 2 ≤ b3) (h3 : b3 ≤ p3)
    (hb4 : 2 ≤ b4) (h4 : b4 ≤ p4) :
    105 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) < 104 * b1 * b2 * b3 * b4 := by
  have r1 := ratio_mono hb1 h1
  have r2 := ratio_mono hb2 h2
  have r3 := ratio_mono hb3 h3
  have r4 := ratio_mono hb4 h4
  have hpos : 0 < (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) := by
    repeat' apply Nat.mul_pos
    all_goals omega
  have hstep : ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
      (104 * b1 * b2 * b3 * b4) ≥
      (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (104 * p1 * p2 * p3 * p4) := by
    calc (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (104 * p1 * p2 * p3 * p4)
        = 104 * (p1 * (b1 - 1)) * (p2 * (b2 - 1)) * (p3 * (b3 - 1)) * (p4 * (b4 - 1)) := by ring
      _ ≤ 104 * (b1 * (p1 - 1)) * (b2 * (p2 - 1)) * (b3 * (p3 - 1)) * (b4 * (p4 - 1)) := by gcongr
      _ = ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (104 * b1 * b2 * b3 * b4) := by ring
  have hlt : ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
      (105 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1)) <
      ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (104 * b1 * b2 * b3 * b4) := by
    calc ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) *
          (105 * (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1))
        = (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) *
          (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) := by ring
      _ < (b1 - 1) * (b2 - 1) * (b3 - 1) * (b4 - 1) * (104 * p1 * p2 * p3 * p4) := by
          apply Nat.mul_lt_mul_of_pos_left hineq
          repeat' apply Nat.mul_pos
          all_goals omega
      _ ≤ ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (104 * b1 * b2 * b3 * b4) := hstep
  exact (mul_lt_mul_iff_right₀ hpos).mp hlt

private lemma p2_le_16700 {p1 p2 p3 p4 : ℕ}
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (h107 : 107 ≤ p1) (h23 : p2 < p3) (h34 : p3 < p4) : p2 ≤ 16700 := by
  by_contra! hgt
  have h := four_prime_bound_eval hineq (b1 := 107) (b2 := 16701) (b3 := 16701) (b4 := 16701)
    (by omega) h107 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  norm_num at h

private lemma p2_le_474 {p1 p2 p3 p4 : ℕ}
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (h311 : 311 ≤ p1) (h23 : p2 < p3) (h34 : p3 < p4) : p2 ≤ 474 := by
  by_contra! hgt
  have h := four_prime_bound_eval hineq (b1 := 311) (b2 := 475) (b3 := 475) (b4 := 475)
    (by omega) h311 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  norm_num at h

private lemma p3_le_640 {p1 p2 p3 p4 : ℕ}
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (h311 : 311 ≤ p1) (h12 : p1 + 2 ≤ p2) (h34 : p3 < p4) : p3 ≤ 640 := by
  by_contra! hgt
  have h := four_prime_bound_eval hineq (b1 := 311) (b2 := 313) (b3 := 641) (b4 := 641)
    (by omega) h311 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  norm_num at h

/- ### Part 5: Two-prime seed for Regime 2 (`311 ≤ q1 ≤ 474`, `q1 + 2 ≤ q2 ≤ 640`) -/

private lemma coprime_315_of_prime_ge {q : ℕ} (hq : q.Prime) (hge : 107 ≤ q) :
    (315 : ℕ).Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by decide
  rw [h315] at hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | h7
  · rcases hq.dvd_mul.mp h1 with h2 | h5
    · rcases hq.dvd_mul.mp h2 with h3 | h3 <;>
        have := Nat.le_of_dvd (by omega) h3 <;> omega
    · have := Nat.le_of_dvd (by omega) h5; omega
  · have := Nat.le_of_dvd (by omega) h7; omega

/-- Helper: adding all 11 multiples `{1,3,5,7,9,15,21,35,45,63,105} * v` in order to a set `A`
already covering `L`. -/
private lemma covers_insert_315P_scaled {A : Finset ℕ} {v L : ℕ}
    (hcov : Covers A L)
    (hdisj : Disjoint A ((315 : ℕ).properDivisors.image (· * v)))
    (hv : 107 ≤ v)
    (h1 : v + 2 * L ≤ (∑ x ∈ A, x) + 1)
    (h3 : 2 * v + 2 * L ≤ (∑ x ∈ A, x) + 1) :
    Covers (A ∪ (315 : ℕ).properDivisors.image (· * v)) L := by
  have hP : (315 : ℕ).properDivisors = {105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1} := by decide
  rw [hP] at hdisj ⊢
  have hvpos : 0 < v := by omega
  have hmem (c : ℕ) (hc : c ∈ ({105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1} : Finset ℕ)) :
      c * v ∉ A := by
    intro h
    exact Finset.disjoint_left.mp hdisj h (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  -- Fold insert over the 11 elements in increasing order
  have hEq : A ∪ ({105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1} : Finset ℕ).image (· * v) =
      insert (105 * v) (insert (63 * v) (insert (45 * v) (insert (35 * v)
        (insert (21 * v) (insert (15 * v) (insert (9 * v) (insert (7 * v)
          (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))))))))) := by
    rw [Finset.union_comm]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.insert_union,
      Finset.singleton_union]
  rw [hEq]
  have hn1 : 1 * v ∉ A := hmem 1 (by decide)
  have hC1 : Covers (insert (1 * v) A) L := covers_insert hn1 hcov (by omega)
  have hS1 : ∑ x ∈ insert (1 * v) A, x = (∑ x ∈ A, x) + 1 * v := by
    rw [Finset.sum_insert hn1, add_comm]
  have hn3 : 3 * v ∉ insert (1 * v) A := by simp [hmem 3 (by decide)]; omega
  have hC3 : Covers (insert (3 * v) (insert (1 * v) A)) L := covers_insert hn3 hC1 (by omega)
  have hS3 : ∑ x ∈ insert (3 * v) (insert (1 * v) A), x = (∑ x ∈ A, x) + 4 * v := by
    rw [Finset.sum_insert hn3, hS1]; ring
  have hn5 : 5 * v ∉ insert (3 * v) (insert (1 * v) A) := by
    simp [hmem 5 (by decide)]; omega
  have hC5 : Covers (insert (5 * v) (insert (3 * v) (insert (1 * v) A))) L :=
    covers_insert hn5 hC3 (by omega)
  have hS5 : ∑ x ∈ insert (5 * v) (insert (3 * v) (insert (1 * v) A)), x =
      (∑ x ∈ A, x) + 9 * v := by
    rw [Finset.sum_insert hn5, hS3]; ring
  have hn7 : 7 * v ∉ insert (5 * v) (insert (3 * v) (insert (1 * v) A)) := by
    simp [hmem 7 (by decide)]; omega
  have hC7 : Covers (insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))) L :=
    covers_insert hn7 hC5 (by omega)
  have hS7 : ∑ x ∈ insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A))), x =
      (∑ x ∈ A, x) + 16 * v := by
    rw [Finset.sum_insert hn7, hS5]; ring
  have hn9 : 9 * v ∉ insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A))) := by
    simp [hmem 9 (by decide)]; omega
  have hC9 := covers_insert hn9 hC7 (by omega)
  have hS9 : ∑ x ∈ insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v)
      (insert (1 * v) A)))), x = (∑ x ∈ A, x) + 25 * v := by
    rw [Finset.sum_insert hn9, hS7]; ring
  have hn15 : 15 * v ∉ insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v)
      (insert (1 * v) A)))) := by simp [hmem 15 (by decide)]; omega
  have hC15 := covers_insert hn15 hC9 (by omega)
  have hS15 : ∑ x ∈ insert (15 * v) (insert (9 * v) (insert (7 * v) (insert (5 * v)
      (insert (3 * v) (insert (1 * v) A))))), x = (∑ x ∈ A, x) + 40 * v := by
    rw [Finset.sum_insert hn15, hS9]; ring
  have hn21 : 21 * v ∉ insert (15 * v) (insert (9 * v) (insert (7 * v) (insert (5 * v)
      (insert (3 * v) (insert (1 * v) A))))) := by simp [hmem 21 (by decide)]; omega
  have hC21 := covers_insert hn21 hC15 (by omega)
  have hS21 : ∑ x ∈ insert (21 * v) (insert (15 * v) (insert (9 * v) (insert (7 * v)
      (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))))), x = (∑ x ∈ A, x) + 61 * v := by
    rw [Finset.sum_insert hn21, hS15]; ring
  have hn35 : 35 * v ∉ insert (21 * v) (insert (15 * v) (insert (9 * v) (insert (7 * v)
      (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))))) := by
    simp [hmem 35 (by decide)]; omega
  have hC35 := covers_insert hn35 hC21 (by omega)
  have hS35 : ∑ x ∈ insert (35 * v) (insert (21 * v) (insert (15 * v) (insert (9 * v)
      (insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A))))))), x =
      (∑ x ∈ A, x) + 96 * v := by
    rw [Finset.sum_insert hn35, hS21]; ring
  have hn45 : 45 * v ∉ insert (35 * v) (insert (21 * v) (insert (15 * v) (insert (9 * v)
      (insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A))))))) := by
    simp [hmem 45 (by decide)]; omega
  have hC45 := covers_insert hn45 hC35 (by omega)
  have hS45 : ∑ x ∈ insert (45 * v) (insert (35 * v) (insert (21 * v) (insert (15 * v)
      (insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))))))), x =
      (∑ x ∈ A, x) + 141 * v := by
    rw [Finset.sum_insert hn45, hS35]; ring
  have hn63 : 63 * v ∉ insert (45 * v) (insert (35 * v) (insert (21 * v) (insert (15 * v)
      (insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v) (insert (1 * v) A)))))))) := by
    simp [hmem 63 (by decide)]; omega
  have hC63 := covers_insert hn63 hC45 (by omega)
  have hS63 : ∑ x ∈ insert (63 * v) (insert (45 * v) (insert (35 * v) (insert (21 * v)
      (insert (15 * v) (insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v)
      (insert (1 * v) A))))))))), x = (∑ x ∈ A, x) + 204 * v := by
    rw [Finset.sum_insert hn63, hS45]; ring
  have hn105 : 105 * v ∉ insert (63 * v) (insert (45 * v) (insert (35 * v) (insert (21 * v)
      (insert (15 * v) (insert (9 * v) (insert (7 * v) (insert (5 * v) (insert (3 * v)
      (insert (1 * v) A))))))))) := by simp [hmem 105 (by decide)]; omega
  exact covers_insert hn105 hC63 (by omega)

/-- Core 2-shift coverage of `A2 = 315.divisors ∪ q1 * 315.properDivisors ∪ q2 * 315.properDivisors`,
upgraded to `(315 * q1 * q2).properDivisors` with threshold `L = 3612` (when `q1 ≤ 401, q2 ≤ 474`)
or `L = 19000` (for any `311 ≤ q1 ≤ 474, q1 + 2 ≤ q2 ≤ 640`). -/
private lemma covers_315_q1_q2 {q1 q2 L : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime)
    (hlo1 : 311 ≤ q1) (hhi1 : q1 ≤ 474)
    (h12 : q1 + 2 ≤ q2) (hhi2 : q2 ≤ 640)
    (hL : (q1 ≤ 401 ∧ q2 ≤ 474 ∧ L = 3612) ∨ L = 19000) :
    Covers (315 * q1 * q2).properDivisors L := by
  have hc1 : (315 : ℕ).Coprime q1 := coprime_315_of_prime_ge hq1 (by omega)
  have hc2 : (315 : ℕ).Coprime q2 := coprime_315_of_prime_ge hq2 (by omega)
  have hc12 : q1.Coprime q2 := hq1.coprime_iff_not_dvd.mpr (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq1 hq2).mp h; omega)
  set D315 := (315 : ℕ).divisors
  set P315 := (315 : ℕ).properDivisors
  set B1 := P315.image (· * q1)
  set B2 := P315.image (· * q2)
  set A2 := D315 ∪ B1 ∪ B2
  have hdisj_D_B1 : Disjoint D315 B1 := by
    rw [Finset.disjoint_left]
    intro d hd hb
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    exact hq1.not_dvd_one (Nat.dvd_gcd dvd_rfl (dvd_trans ⟨k, mul_comm k q1⟩ hd.1) |>.trans
      (by rw [hc1.symm.gcd_eq_one]))
  have hdisj_D_B2 : Disjoint D315 B2 := by
    rw [Finset.disjoint_left]
    intro d hd hb
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    exact hq2.not_dvd_one (Nat.dvd_gcd dvd_rfl (dvd_trans ⟨k, mul_comm k q2⟩ hd.1) |>.trans
      (by rw [hc2.symm.gcd_eq_one]))
  have hdisj_B1_B2 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨a, ha, rfl⟩ := h1
    obtain ⟨b, hb, hab⟩ := h2
    have hq2_dvd : q2 ∣ a * q1 := ⟨b, by rw [← hab, mul_comm]⟩
    have hq2_a : q2 ∣ a := hc12.symm.dvd_of_dvd_mul_right hq2_dvd
    have ha_dvd : a ∣ 315 := (Nat.mem_properDivisors.mp ha).1
    exact hq2.not_dvd_one (Nat.dvd_gcd dvd_rfl (hq2_a.trans ha_dvd) |>.trans
      (by rw [hc2.symm.gcd_eq_one]))
  have hdisj_DB1_B2 : Disjoint (D315 ∪ B1) B2 :=
    Finset.disjoint_union_left.mpr ⟨hdisj_D_B2, hdisj_B1_B2⟩
  have hsumA2 : ∑ d ∈ A2, d = 624 + 309 * q1 + 309 * q2 := by
    rw [Finset.sum_union hdisj_DB1_B2, Finset.sum_union hdisj_D_B1, sum_divisors_315,
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hq1.pos hab),
      Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_right hq2.pos hab),
      ← Finset.sum_mul, ← Finset.sum_mul, sum_properDivisors_315]
  have hreach_A2 (r a b : ℕ)
      (hr : (3 ≤ r ∧ r ≤ 306) ∨ (318 ≤ r ∧ r ≤ 621))
      (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 306) ∨ a = 308 ∨ a = 309)
      (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 306) ∨ b = 308 ∨ b = 309) :
      Reach A2 (r + a * q1 + b * q2) := by
    have h1 := reach_union_disj hdisj_D_B1 (reach_315_div_intervals hr)
      (reach_scale hq1.pos (reach_315_proper ha))
    exact reach_union_disj hdisj_DB1_B2 h1 (reach_scale hq2.pos (reach_315_proper hb))
  -- Prove Covers A2 L via the 2-shift gap-bridging trick!
  have hcovA2 : Covers A2 L := by
    apply covers_of_half
    intro x hlo hhi
    rw [hsumA2] at hhi
    by_cases hgap : q2 - q1 ≤ 303
    · -- Shift by k * (q2 - q1) ∈ [12, 303] with k = 1 or 6!
      let k := if 12 ≤ q2 - q1 then 1 else 6
      have hk_range : 12 ≤ k * (q2 - q1) ∧ k * (q2 - q1) ≤ 303 := by
        dsimp [k]; split_ifs <;> omega
      have hstart : 9 * q1 + 3 ≤ L := by
        rcases hL with ⟨hq1', _, rfl⟩ | rfl <;> omega
      -- Choose b = 0 if x ≤ 300 * q1 + 621, else b = (x - 9*q1 - 3) / q2 clamped if b = 2!
      have hblock (a b : ℕ) (ha_lo : 9 ≤ a) (ha_hi : a ≤ 300)
          (hb_ok : b = 0 ∨ (3 ≤ b ∧ b ≤ 300))
          (hx_lo : a * q1 + b * q2 + 3 ≤ x) (hx_hi : x ≤ a * q1 + b * q2 + 621) :
          Reach A2 x := by
        set r := x - (a * q1 + b * q2)
        by_cases h1 : (3 ≤ r ∧ r ≤ 306) ∨ (318 ≤ r ∧ r ≤ 621)
        · have heq : r + a * q1 + b * q2 = x := by omega
          simpa [heq] using hreach_A2 r a b h1 (by omega) (by omega)
        · -- r ∈ [307, 317]: shift to (a - k, b + k)!
          set r' := r - k * (q2 - q1)
          have hr' : 3 ≤ r' ∧ r' ≤ 306 := by omega
          have heq : r' + (a - k) * q1 + (b + k) * q2 = x := by
            have hk_le_a : k ≤ a := by dsimp [k]; split_ifs <;> omega
            have h1' : k * (q2 - q1) ≤ x - (a * q1 + b * q2) := by omega
            have h2' : a * q1 + b * q2 ≤ x := by omega
            have hq12 : q1 ≤ q2 := by omega
            dsimp only [r', r]
            zify [hk_le_a, hq12, h1', h2']
            ring
          have hbk : b + k = 0 ∨ b + k = 1 ∨ (3 ≤ b + k ∧ b + k ≤ 306) ∨
              b + k = 308 ∨ b + k = 309 := by
            dsimp [k]; split_ifs
            · rcases hb_ok with rfl | ⟨_, _⟩
              · exact Or.inr (Or.inl rfl)
              · omega
            · omega
          have hak : a - k = 0 ∨ a - k = 1 ∨ (3 ≤ a - k ∧ a - k ≤ 306) ∨
              a - k = 308 ∨ a - k = 309 := by
            dsimp [k]; split_ifs <;> omega
          simpa [heq] using hreach_A2 r' (a - k) (b + k) (Or.inl hr') hak hbk
      -- Actually split ONLY between b = 0 and b ≥ 3 (skip b = 1 completely since 300*q1 + 621 ≥ 9*q1 + 3*q2 + 3!)
      by_cases hx0 : x ≤ 300 * q1 + 621
      · set a := (x - 3) / q1
        have ha_lo : a * q1 ≤ x - 3 := Nat.div_mul_le_self (x - 3) q1
        have ha_hi : x - 3 < a * q1 + q1 := Nat.lt_div_mul_add (a := x - 3) hq1.pos
        by_cases ha300 : a ≤ 300
        · have ha_ge9 : 9 ≤ a := (Nat.le_div_iff_mul_le hq1.pos).mpr (by omega)
          exact hblock a 0 ha_ge9 ha300 (Or.inl rfl) (by omega) (by omega)
        · have h301 : 301 * q1 ≤ a * q1 := Nat.mul_le_mul_right q1 (by omega)
          exact hblock 300 0 (by omega) le_rfl (Or.inl rfl) (by omega) (by omega)
      · -- x > 300 * q1 + 621 ≥ 9 * q1 + 3 * q2 + 3; pick b_raw = (x - 9*q1 - 3) / q2 ∈ [3, 300]!
        have hx_ge3 : 9 * q1 + 3 * q2 + 3 ≤ x := by omega
        set b_raw := (x - 9 * q1 - 3) / q2
        have hb_lo : b_raw * q2 ≤ x - 9 * q1 - 3 := Nat.div_mul_le_self _ q2
        have hb_hi : x - 9 * q1 - 3 < b_raw * q2 + q2 := Nat.lt_div_mul_add (a := x - 9 * q1 - 3) hq2.pos
        have hb_ge3 : 3 ≤ b_raw := (Nat.le_div_iff_mul_le hq2.pos).mpr (by omega)
        have hb_le300 : b_raw ≤ 300 := by
          have hlt : b_raw < 301 := (Nat.div_lt_iff_lt_mul hq2.pos).mpr (by omega)
          omega
        -- x - b_raw * q2 ∈ [9 * q1 + 3, 9 * q1 + q2 + 2] ⊆ [9 * q1 + 3, 300 * q1 + 621]!
        set y := x - b_raw * q2
        have hy_lo : 9 * q1 + 3 ≤ y := by omega
        have hy_hi : y ≤ 300 * q1 + 621 := by omega
        set a := (y - 3) / q1
        have ha_lo : a * q1 ≤ y - 3 := Nat.div_mul_le_self (y - 3) q1
        have ha_hi : y - 3 < a * q1 + q1 := Nat.lt_div_mul_add (a := y - 3) hq1.pos
        have ha_ge9 : 9 ≤ a := (Nat.le_div_iff_mul_le hq1.pos).mpr (by omega)
        have ha_le300 : a ≤ 300 := by
          have hlt : a < 301 := (Nat.div_lt_iff_lt_mul hq1.pos).mpr (by omega)
          omega
        exact hblock a b_raw ha_ge9 ha_le300 (Or.inr ⟨hb_ge3, hb_le300⟩)
          (by omega) (by omega)
    · -- Case q2 - q1 ≥ 304: then L = 19000, q1 ≤ 336, 615 ≤ q2 ≤ 640!
      have hL19 : L = 19000 := by
        rcases hL with ⟨_, hq2', _⟩ | rfl
        · omega
        · rfl
      have hq1_le : q1 ≤ 336 := by omega
      have hq2_ge : 615 ≤ q2 := by omega
      have hq2_odd : q2 % 2 = 1 := by
        rcases hq2.eq_two_or_odd with h | h <;> omega
      -- |2*q1 - q2| is odd, hence ≥ 1, and ≤ 57!
      -- Pick (da, db) = (2*k, -k) if 2*q1 > q2 else (-2*k, k) with k = 1 or 12,
      -- so shift δ = k * |2*q1 - q2| ∈ [12, 132] ⊆ [12, 303]!
      have hblock2 (a b : ℕ) (ha_lo : 27 ≤ a) (ha_hi : a ≤ 280)
          (hb_lo : 15 ≤ b) (hb_hi : b ≤ 290)
          (hx_lo : a * q1 + b * q2 + 3 ≤ x) (hx_hi : x ≤ a * q1 + b * q2 + 621) :
          Reach A2 x := by
        set r := x - (a * q1 + b * q2)
        by_cases h1 : (3 ≤ r ∧ r ≤ 306) ∨ (318 ≤ r ∧ r ≤ 621)
        · have heq : r + a * q1 + b * q2 = x := by omega
          simpa [heq] using hreach_A2 r a b h1 (by omega) (by omega)
        · by_cases hsign : q2 < 2 * q1
          · let k := if 12 ≤ 2 * q1 - q2 then 1 else 12
            have hδ : 12 ≤ k * (2 * q1 - q2) ∧ k * (2 * q1 - q2) ≤ 132 := by
              dsimp [k]; split_ifs <;> omega
            set r' := r - k * (2 * q1 - q2)
            have hr' : 3 ≤ r' ∧ r' ≤ 306 := by omega
            have hkle : k ≤ b := by dsimp [k]; split_ifs <;> omega
            have heq : r' + (a + 2 * k) * q1 + (b - k) * q2 = x := by
              have h1' : k * (2 * q1 - q2) ≤ x - (a * q1 + b * q2) := by omega
              have h2' : a * q1 + b * q2 ≤ x := by omega
              have hq : q2 ≤ 2 * q1 := by omega
              dsimp only [r', r]
              zify [hkle, hq, h1', h2']
              ring
            have ha' : a + 2 * k = 0 ∨ a + 2 * k = 1 ∨ (3 ≤ a + 2 * k ∧ a + 2 * k ≤ 306) ∨
                a + 2 * k = 308 ∨ a + 2 * k = 309 := by dsimp [k]; split_ifs <;> omega
            have hb' : b - k = 0 ∨ b - k = 1 ∨ (3 ≤ b - k ∧ b - k ≤ 306) ∨
                b - k = 308 ∨ b - k = 309 := by dsimp [k]; split_ifs <;> omega
            simpa [heq] using hreach_A2 r' (a + 2 * k) (b - k) (Or.inl hr') ha' hb'
          · have hgt2 : 2 * q1 < q2 := by omega
            let k := if 12 ≤ q2 - 2 * q1 then 1 else 12
            have hδ : 12 ≤ k * (q2 - 2 * q1) ∧ k * (q2 - 2 * q1) ≤ 132 := by
              dsimp [k]; split_ifs <;> omega
            set r' := r - k * (q2 - 2 * q1)
            have hr' : 3 ≤ r' ∧ r' ≤ 306 := by omega
            have h2kle : 2 * k ≤ a := by dsimp [k]; split_ifs <;> omega
            have heq : r' + (a - 2 * k) * q1 + (b + k) * q2 = x := by
              have h1' : k * (q2 - 2 * q1) ≤ x - (a * q1 + b * q2) := by omega
              have h2' : a * q1 + b * q2 ≤ x := by omega
              have hq : 2 * q1 ≤ q2 := by omega
              dsimp only [r', r]
              zify [h2kle, hq, h1', h2']
              ring
            have ha' : a - 2 * k = 0 ∨ a - 2 * k = 1 ∨ (3 ≤ a - 2 * k ∧ a - 2 * k ≤ 306) ∨
                a - 2 * k = 308 ∨ a - 2 * k = 309 := by dsimp [k]; split_ifs <;> omega
            have hb' : b + k = 0 ∨ b + k = 1 ∨ (3 ≤ b + k ∧ b + k ≤ 306) ∨
                b + k = 308 ∨ b + k = 309 := by dsimp [k]; split_ifs <;> omega
            simpa [heq] using hreach_A2 r' (a - 2 * k) (b + k) (Or.inl hr') ha' hb'
      -- Now represent x ∈ [19000, sumA2 / 2] with a ∈ [27, 280] and b ∈ [15, 290]!
      have hx_start : 27 * q1 + 15 * q2 + 3 ≤ x := by omega
      set b_raw := (x - 27 * q1 - 3) / q2
      have hb_lo : b_raw * q2 ≤ x - 27 * q1 - 3 := Nat.div_mul_le_self _ q2
      have hb_hi : x - 27 * q1 - 3 < b_raw * q2 + q2 := Nat.lt_div_mul_add (a := x - 27 * q1 - 3) hq2.pos
      have hb_ge15 : 15 ≤ b_raw := (Nat.le_div_iff_mul_le hq2.pos).mpr (by omega)
      have hb_le290 : b_raw ≤ 290 := by
        have hlt : b_raw < 291 := (Nat.div_lt_iff_lt_mul hq2.pos).mpr (by omega)
        omega
      set y := x - b_raw * q2
      have hy_lo : 27 * q1 + 3 ≤ y := by omega
      have hy_hi : y ≤ 280 * q1 + 621 := by omega
      set a := (y - 3) / q1
      have ha_lo : a * q1 ≤ y - 3 := Nat.div_mul_le_self _ q1
      have ha_hi : y - 3 < a * q1 + q1 := Nat.lt_div_mul_add (a := y - 3) hq1.pos
      have ha_ge27 : 27 ≤ a := (Nat.le_div_iff_mul_le hq1.pos).mpr (by omega)
      have ha_le280 : a ≤ 280 := by
        have hlt : a < 281 := (Nat.div_lt_iff_lt_mul hq1.pos).mpr (by omega)
        omega
      exact hblock2 a b_raw ha_ge27 ha_le280 hb_ge15 hb_le290 (by omega) (by omega)
  -- Now upgrade A2 → A3 = A2 ∪ {315*q1, 315*q2} → (315 * q1 * q2).properDivisors!
  have hnot_315q1 : 315 * q1 ∉ A2 := by
    simp only [A2, B1, B2, D315, P315, Finset.mem_union, Finset.mem_image,
      Nat.mem_divisors, Nat.mem_properDivisors, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; have := Nat.le_of_dvd (by omega) h.1; omega
    · rintro ⟨a, ha, hab⟩
      have : a = 315 := Nat.eq_of_mul_eq_mul_right hq1.pos hab
      omega
    · rintro ⟨b, hb, hab⟩
      have hq2_dvd : q2 ∣ 315 * q1 := ⟨b, by rw [← hab, mul_comm]⟩
      have hq2_315 : q2 ∣ 315 := hc12.symm.dvd_of_dvd_mul_right hq2_dvd
      exact hq2.not_dvd_one (Nat.dvd_gcd dvd_rfl hq2_315 |>.trans (by rw [hc2.symm.gcd_eq_one]))
  have hcovA2' : Covers (insert (315 * q1) A2) L := by
    apply covers_insert hnot_315q1 hcovA2
    rw [hsumA2]
    rcases hL with ⟨hq1', hq2', rfl⟩ | rfl <;> omega
  have hnot_315q2 : 315 * q2 ∉ insert (315 * q1) A2 := by
    simp only [Finset.mem_insert, A2, B1, B2, D315, P315, Finset.mem_union, Finset.mem_image,
      Nat.mem_divisors, Nat.mem_properDivisors, not_or]
    refine ⟨by omega, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := Nat.le_of_dvd (by omega) h.1; omega
    · rintro ⟨a, ha, hab⟩
      have hq1_dvd : q1 ∣ 315 * q2 := ⟨a, by rw [← hab, mul_comm]⟩
      have hq1_315 : q1 ∣ 315 := hc12.dvd_of_dvd_mul_right hq1_dvd
      exact hq1.not_dvd_one (Nat.dvd_gcd dvd_rfl hq1_315 |>.trans (by rw [hc1.symm.gcd_eq_one]))
    · rintro ⟨b, hb, hab⟩
      have : b = 315 := Nat.eq_of_mul_eq_mul_right hq2.pos hab
      omega
  have hsumA2' : ∑ d ∈ insert (315 * q1) A2, d = 624 + 624 * q1 + 309 * q2 := by
    rw [Finset.sum_insert hnot_315q1, hsumA2]; ring
  have hcovA3 : Covers (insert (315 * q2) (insert (315 * q1) A2)) L := by
    apply covers_insert hnot_315q2 hcovA2'
    rw [hsumA2']
    rcases hL with ⟨hq1', hq2', rfl⟩ | rfl <;> omega
  have hsumA3 : ∑ d ∈ insert (315 * q2) (insert (315 * q1) A2), d =
      624 + 624 * q1 + 624 * q2 := by
    rw [Finset.sum_insert hnot_315q2, hsumA2']; ring
  set A3 := insert (315 * q2) (insert (315 * q1) A2)
  have hdisj_A3_B12 : Disjoint A3 (P315.image (· * (q1 * q2))) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Finset.mem_image] at hd2
    obtain ⟨u, hu, rfl⟩ := hd2
    have hq1d : q1 ∣ u * (q1 * q2) := ⟨u * q2, by ring⟩
    have hq2d : q2 ∣ u * (q1 * q2) := ⟨u * q1, by ring⟩
    simp only [A3, A2, B1, B2, D315, P315, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Nat.mem_divisors, Nat.mem_properDivisors] at hd1
    rcases hd1 with h | h | (⟨h, _⟩ | ⟨a, ha, hab⟩) | ⟨b, hb, hab⟩
    · have : q1 ∣ 315 * q2 := h ▸ hq1d
      have h1 : q1 ∣ 315 := hc12.dvd_of_dvd_mul_right this
      exact hq1.not_dvd_one (Nat.dvd_gcd dvd_rfl h1 |>.trans (by rw [hc1.symm.gcd_eq_one]))
    · have : q2 ∣ 315 * q1 := h ▸ hq2d
      have h2 : q2 ∣ 315 := hc12.symm.dvd_of_dvd_mul_right this
      exact hq2.not_dvd_one (Nat.dvd_gcd dvd_rfl h2 |>.trans (by rw [hc2.symm.gcd_eq_one]))
    · exact hq1.not_dvd_one (Nat.dvd_gcd dvd_rfl (hq1d.trans h) |>.trans
        (by rw [hc1.symm.gcd_eq_one]))
    · have : q2 ∣ a * q1 := hab ▸ hq2d
      have h2 : q2 ∣ a := hc12.symm.dvd_of_dvd_mul_right this
      exact hq2.not_dvd_one (Nat.dvd_gcd dvd_rfl (h2.trans ha.1) |>.trans
        (by rw [hc2.symm.gcd_eq_one]))
    · have : q1 ∣ b * q2 := hab ▸ hq1d
      have h1 : q1 ∣ b := hc12.dvd_of_dvd_mul_right this
      exact hq1.not_dvd_one (Nat.dvd_gcd dvd_rfl (h1.trans hb.1) |>.trans
        (by rw [hc1.symm.gcd_eq_one]))
  have hcov_all : Covers (A3 ∪ P315.image (· * (q1 * q2))) L := by
    have hq12_ge : 311 * 313 ≤ q1 * q2 := Nat.mul_le_mul hlo1 (by omega)
    have hq12_box : (q1 - 311) * (q2 - 311) ≤ 163 * 329 := Nat.mul_le_mul (by omega) (by omega)
    have hq12_id : q1 * q2 + 311 * 311 = (q1 - 311) * (q2 - 311) + 311 * q1 + 311 * q2 := by
      zify [(by omega : 311 ≤ q1), (by omega : 311 ≤ q2)]; ring
    apply covers_insert_315P_scaled hcovA3 hdisj_A3_B12 (by omega)
    · rw [hsumA3]
      rcases hL with ⟨hq1', hq2', rfl⟩ | rfl <;> omega
    · rw [hsumA3]
      rcases hL with ⟨hq1', hq2', rfl⟩ | rfl <;> omega
  -- Show A3 ∪ P315.image (· * (q1 * q2)) = (315 * q1 * q2).properDivisors!
  have hset_eq : A3 ∪ P315.image (· * (q1 * q2)) = (315 * q1 * q2).properDivisors := by
    ext d
    simp only [A3, A2, B1, B2, D315, P315, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro ((rfl | rfl | (⟨hd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩) | ⟨b, ⟨hb, _⟩, rfl⟩) | ⟨u, ⟨hu, hult⟩, rfl⟩)
      · refine ⟨⟨q1, by ring⟩, ?_⟩
        calc 315 * q2 < (315 * q2) * q1 := lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hq2.pos) hq1.one_lt
          _ = 315 * q1 * q2 := by ring
      · exact ⟨⟨q2, by ring⟩, lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hq1.pos) hq2.one_lt⟩
      · refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd q1) q2, ?_⟩
        have h1 : d ≤ 315 := Nat.le_of_dvd (by omega) hd
        calc d ≤ 315 := h1
          _ < 315 * q1 := lt_mul_of_one_lt_right (by omega) hq1.one_lt
          _ < 315 * q1 * q2 := lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hq1.pos) hq2.one_lt
      · refine ⟨dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right ha q1) q2, ?_⟩
        have h1 : a ≤ 315 := Nat.le_of_dvd (by omega) ha
        calc a * q1 ≤ 315 * q1 := Nat.mul_le_mul_right q1 h1
          _ < 315 * q1 * q2 := lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hq1.pos) hq2.one_lt
      · refine ⟨?_, ?_⟩
        · obtain ⟨k, hk⟩ := hb
          exact ⟨k * q1, by rw [hk]; ring⟩
        · have h1 : b ≤ 315 := Nat.le_of_dvd (by omega) hb
          calc b * q2 ≤ 315 * q2 := Nat.mul_le_mul_right q2 h1
            _ < (315 * q2) * q1 := lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hq2.pos) hq1.one_lt
            _ = 315 * q1 * q2 := by ring
      · refine ⟨?_, ?_⟩
        · obtain ⟨k, hk⟩ := hu
          exact ⟨k, by rw [hk]; ring⟩
        · calc u * (q1 * q2) < 315 * (q1 * q2) :=
              Nat.mul_lt_mul_of_pos_right hult (Nat.mul_pos hq1.pos hq2.pos)
            _ = 315 * q1 * q2 := by ring
    · rintro ⟨hdvd, hlt⟩
      by_cases h1 : q1 ∣ d
      · obtain ⟨d1, rfl⟩ := h1
        have hd1 : d1 ∣ 315 * q2 := by
          have : q1 * d1 ∣ q1 * (315 * q2) := by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd
          exact (Nat.mul_dvd_mul_iff_left hq1.pos).mp this
        by_cases h2 : q2 ∣ d1
        · obtain ⟨u, rfl⟩ := h2
          have hu : u ∣ 315 := by
            have : q2 * u ∣ q2 * 315 := by simpa [mul_comm] using hd1
            exact (Nat.mul_dvd_mul_iff_left hq2.pos).mp this
          right
          refine ⟨u, ⟨hu, ?_⟩, by ring⟩
          have hle := Nat.le_of_dvd (by omega) hu
          by_contra hge
          have hu315 : u = 315 := by omega
          subst hu315
          have heq : q1 * (q2 * 315) = 315 * q1 * q2 := by ring
          omega
        · have hu : d1 ∣ 315 := (hq2.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_right hd1
          have hle := Nat.le_of_dvd (by omega) hu
          rcases lt_or_eq_of_le hle with hlt1 | rfl
          · left; right; right; left; right; exact ⟨d1, ⟨hu, hlt1⟩, mul_comm d1 q1⟩
          · left; right; left; exact mul_comm q1 315
      · have hd2 : d ∣ 315 * q2 := by
          have hdvd' : d ∣ (315 * q2) * q1 := by simpa [mul_assoc, mul_left_comm, mul_comm] using hdvd
          exact (hq1.coprime_iff_not_dvd.mpr h1).symm.dvd_of_dvd_mul_right hdvd'
        by_cases h2 : q2 ∣ d
        · obtain ⟨u, rfl⟩ := h2
          have hu : u ∣ 315 := by
            have : q2 * u ∣ q2 * 315 := by simpa [mul_comm] using hd2
            exact (Nat.mul_dvd_mul_iff_left hq2.pos).mp this
          have hle := Nat.le_of_dvd (by omega) hu
          rcases lt_or_eq_of_le hle with hlt2 | rfl
          · left; right; right; right; exact ⟨u, ⟨hu, hlt2⟩, mul_comm u q2⟩
          · left; left; exact mul_comm q2 315
        · have hu : d ∣ 315 := (hq2.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_right hd2
          left; right; right; left; left; exact ⟨hu, by omega⟩
  rwa [← hset_eq]

/- ### Part 6: Small excess `E < 3612` in Regime 2 (`311 ≤ p1 ≤ 401`) -/

/-- Check `(349, 353, 359)` with `p4 ∈ {911, 919, 929}`: every box of `(a_i = 1 vs ≥ 2)`
is either deficient (`hi ≤ 2`) or has `lo ≥ 2 + 1/10^6`. -/
private def boxCheck349 : Bool :=
  [911, 919, 929].all fun p4 =>
    [false, true].all fun b1 =>
      [false, true].all fun b2 =>
        [false, true].all fun b3 =>
          [false, true].all fun b4 =>
            let fLo (p : ℕ) (b : Bool) : ℕ × ℕ :=
              if b then (p * p + p + 1, p * p) else (p + 1, p)
            let fHi (p : ℕ) (b : Bool) : ℕ × ℕ :=
              if b then (p, p - 1) else (p + 1, p)
            let (ln1, ld1) := fLo 349 b1
            let (ln2, ld2) := fLo 353 b2
            let (ln3, ld3) := fLo 359 b3
            let (ln4, ld4) := fLo p4 b4
            let (hn1, hd1) := fHi 349 b1
            let (hn2, hd2) := fHi 353 b2
            let (hn3, hd3) := fHi 359 b3
            let (hn4, hd4) := fHi p4 b4
            let isDef := 104 * hn1 * hn2 * hn3 * hn4 ≤ 105 * hd1 * hd2 * hd3 * hd4
            let isBig := (2000001 : ℕ) * 105 * ld1 * ld2 * ld3 * ld4 ≤
              (1000000 : ℕ) * 208 * ln1 * ln2 * ln3 * ln4
            isDef || isBig

private lemma boxCheck349_ok : boxCheck349 = true := by decide

private lemma not_excess_666_349 {p4 a1 a2 a3 a4 : ℕ}
    (hp4 : p4.Prime) (hgt : 666 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hab : (315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4).Abundant) :
    sigma 1 (315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) -
      2 * (315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) ≠ 666 := by
  set n := 315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4
  have hp1 : Nat.Prime 349 := by norm_num
  have hp2 : Nat.Prime 353 := by norm_num
  have hp3 : Nat.Prime 359 := by norm_num
  have hineq := four_prime_abundancy_ineq hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) hab
  have hp4_le : p4 ≤ 931 := by
    by_contra! hgt931
    have h := four_prime_bound_eval hineq (b1 := 349) (b2 := 353) (b3 := 359) (b4 := 932)
      (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega)
    norm_num at h
  have hc1 : (315 : ℕ).Coprime (349 ^ a1) := (coprime_315_of_prime_ge hp1 (by omega)).pow_right a1
  have hc2 : (315 * 349 ^ a1).Coprime (353 ^ a2) := by
    apply Nat.Coprime.mul_left
    · exact (coprime_315_of_prime_ge hp2 (by omega)).pow_right a2
    · exact (Nat.Coprime.pow_left a1 (by decide : Nat.Coprime 349 353)).pow_right a2
  have hc3 : (315 * 349 ^ a1 * 353 ^ a2).Coprime (359 ^ a3) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact (coprime_315_of_prime_ge hp3 (by omega)).pow_right a3
      · exact (Nat.Coprime.pow_left a1 (by decide : Nat.Coprime 349 359)).pow_right a3
    · exact (Nat.Coprime.pow_left a2 (by decide : Nat.Coprime 353 359)).pow_right a3
  have hc4 : (315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3).Coprime (p4 ^ a4) := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left
        · exact (coprime_315_of_prime_ge hp4 (by omega)).pow_right a4
        · exact ((hp1.coprime_iff_not_dvd.mpr (fun h => by
            have := (Nat.prime_dvd_prime_iff_eq hp1 hp4).mp h; omega)).pow_left a1).pow_right a4
      · exact ((hp2.coprime_iff_not_dvd.mpr (fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp2 hp4).mp h; omega)).pow_left a2).pow_right a4
    · exact ((hp3.coprime_iff_not_dvd.mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hp3 hp4).mp h; omega)).pow_left a3).pow_right a4
  have hsig_eq : sigma 1 n =
      624 * sigma 1 (349 ^ a1) * sigma 1 (353 ^ a2) * sigma 1 (359 ^ a3) * sigma 1 (p4 ^ a4) := by
    change sigma 1 (315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime hc4,
      isMultiplicative_sigma.map_mul_of_coprime hc3,
      isMultiplicative_sigma.map_mul_of_coprime hc2,
      isMultiplicative_sigma.map_mul_of_coprime hc1, sigma_315]
  have hn_ge : 1000000000000 ≤ n := by
    have h1 : 349 ≤ 349 ^ a1 := le_self_pow₀ (by omega) (by omega)
    have h2 : 353 ≤ 353 ^ a2 := le_self_pow₀ (by omega) (by omega)
    have h3 : 359 ≤ 359 ^ a3 := le_self_pow₀ (by omega) (by omega)
    have h4 : 667 ≤ p4 ^ a4 := (by omega : 667 ≤ p4).trans (le_self_pow₀ hp4.one_lt.le (by omega))
    calc 1000000000000 ≤ 315 * 349 * 353 * 359 * 667 := by norm_num
      _ ≤ 315 * 349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4 := by gcongr
  -- Show 2000001 * n ≤ 1000000 * sigma 1 n, hence sigma 1 n - 2 * n ≥ 10^6 > 666!
  suffices hbig : 2000001 * n ≤ 1000000 * sigma 1 n by omega
  by_cases hp4_907 : p4 ≤ 907
  · have hs1 := sigma_prime_pow_ge_one hp1 ha1
    have hs2 := sigma_prime_pow_ge_one hp2 ha2
    have hs3 := sigma_prime_pow_ge_one hp3 ha3
    have hs4 := sigma_prime_pow_ge_one hp4 ha4
    have hratio4 : 908 * p4 ≤ (p4 + 1) * 907 := by omega
    have hmul : 2000001 * (315 * 349 * 353 * 359 * 907) ≤
        1000000 * (624 * 350 * 354 * 360 * 908) := by norm_num
    have hpow_fac (p a : ℕ) (ha : 1 ≤ a) : p * p ^ (a - 1) = p ^ a := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel ha]
    have hpow4 : 907 * (2000001 * n) ≤ 907 * (1000000 * sigma 1 n) := by
      calc 907 * (2000001 * n)
          = (2000001 * (315 * 349 * 353 * 359 * 907)) *
            (349 ^ (a1 - 1) * 353 ^ (a2 - 1) * 359 ^ (a3 - 1) * p4 ^ (a4 - 1)) * p4 := by
            simp only [n]
            rw [← hpow_fac 349 a1 ha1, ← hpow_fac 353 a2 ha2,
              ← hpow_fac 359 a3 ha3, ← hpow_fac p4 a4 ha4]
            ring
        _ ≤ (1000000 * (624 * 350 * 354 * 360 * 908)) *
            (349 ^ (a1 - 1) * 353 ^ (a2 - 1) * 359 ^ (a3 - 1) * p4 ^ (a4 - 1)) * p4 := by
            gcongr
        _ = 1000000 * 624 * ((349 + 1) * 349 ^ (a1 - 1)) * ((353 + 1) * 353 ^ (a2 - 1)) *
            ((359 + 1) * 359 ^ (a3 - 1)) * (908 * p4) * p4 ^ (a4 - 1) := by ring
        _ ≤ 1000000 * 624 * sigma 1 (349 ^ a1) * sigma 1 (353 ^ a2) *
            sigma 1 (359 ^ a3) * ((p4 + 1) * 907) * p4 ^ (a4 - 1) := by gcongr
        _ = 907 * (1000000 * (624 * sigma 1 (349 ^ a1) * sigma 1 (353 ^ a2) *
            sigma 1 (359 ^ a3) * ((p4 + 1) * p4 ^ (a4 - 1)))) := by ring
        _ ≤ 907 * (1000000 * (624 * sigma 1 (349 ^ a1) * sigma 1 (353 ^ a2) *
            sigma 1 (359 ^ a3) * sigma 1 (p4 ^ a4))) := by gcongr
        _ = 907 * (1000000 * sigma 1 n) := by rw [hsig_eq]
    exact (mul_le_mul_iff_right₀ (by omega : 0 < 907)).mp hpow4
  · -- 908 ≤ p4 ≤ 931 and p4.Prime ⇒ p4 ∈ {911, 919, 929}
    have hp4_mem : p4 ∈ ([911, 919, 929] : List ℕ) := by
      have hge : 908 ≤ p4 := by omega
      interval_cases p4 <;> first | (simp; done) | (exfalso; revert hp4; norm_num)
    let b1 : Bool := decide (2 ≤ a1)
    let b2 : Bool := decide (2 ≤ a2)
    let b3 : Bool := decide (2 ≤ a3)
    let b4 : Bool := decide (2 ≤ a4)
    have hchk := boxCheck349_ok
    unfold boxCheck349 at hchk
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      apply_ite Prod.fst, apply_ite Prod.snd] at hchk
    have hcase := hchk p4 hp4_mem b1 (by simp) b2 (by simp) b3 (by simp) b4 (by simp)
    -- Helper bounds for each prime power according to `b = decide (2 ≤ a)`
    have hbound (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) :
        let b := decide (2 ≤ a)
        let ln := if b then p * p + p + 1 else p + 1
        let ld := if b then p * p else p
        let hn := if b then p else p + 1
        let hd := if b then p - 1 else p
        ln * p ^ a ≤ ld * sigma 1 (p ^ a) ∧ hd * sigma 1 (p ^ a) ≤ hn * p ^ a := by
      dsimp only
      by_cases h2 : 2 ≤ a
      · simp only [h2, decide_true, ite_true]
        constructor
        · have hs := sigma_prime_pow_ge_two hp h2
          have hpow : p ^ a = p * p * p ^ (a - 2) := by
            rw [← pow_two, ← pow_add, Nat.add_sub_of_le h2]
          calc (p * p + p + 1) * p ^ a
              = (p * p + p + 1) * (p * p * p ^ (a - 2)) := by rw [hpow]
            _ = p * p * ((p ^ 2 + p + 1) * p ^ (a - 2)) := by ring
            _ ≤ p * p * sigma 1 (p ^ a) := Nat.mul_le_mul_left _ hs
        · have hs := sigma_prime_pow_lt (e := a) hp
          linarith
      · have ha1 : a = 1 := by omega
        subst ha1
        simp only [h2, decide_false, Bool.false_eq_true, ite_false, pow_one]
        have hs : sigma 1 p = p + 1 := by
          have h1 := sigma_one_apply_prime_pow (i := 1) hp
          simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            pow_zero] at h1
          omega
        rw [hs]
        exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩
    obtain ⟨hlo1, hhi1⟩ := hbound 349 a1 hp1 ha1
    obtain ⟨hlo2, hhi2⟩ := hbound 353 a2 hp2 ha2
    obtain ⟨hlo3, hhi3⟩ := hbound 359 a3 hp3 ha3
    obtain ⟨hlo4, hhi4⟩ := hbound p4 a4 hp4 ha4
    rcases hcase with hdef | hok
    · exfalso
      have hgt : 2 * n < sigma 1 n := by
        rw [sigma_one_apply]
        exact Nat.abundant_iff_sum_divisors.mp hab
      set hd1 := if b1 then 349 - 1 else 349
      set hd2 := if b2 then 353 - 1 else 353
      set hd3 := if b3 then 359 - 1 else 359
      set hd4 := if b4 then p4 - 1 else p4
      set hn1 := if b1 then 349 else 349 + 1
      set hn2 := if b2 then 353 else 353 + 1
      set hn3 := if b3 then 359 else 359 + 1
      set hn4 := if b4 then p4 else p4 + 1
      have hhd_pos : 0 < hd1 * hd2 * hd3 * hd4 := by
        have h1 : 0 < hd1 := by dsimp [hd1]; split_ifs <;> omega
        have h2 : 0 < hd2 := by dsimp [hd2]; split_ifs <;> omega
        have h3 : 0 < hd3 := by dsimp [hd3]; split_ifs <;> omega
        have h4 : 0 < hd4 := by dsimp [hd4]; split_ifs <;> omega
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
      have h1 : 2 * n * (hd1 * hd2 * hd3 * hd4) < sigma 1 n * (hd1 * hd2 * hd3 * hd4) :=
        Nat.mul_lt_mul_of_pos_right hgt hhd_pos
      have h2 : sigma 1 n * (hd1 * hd2 * hd3 * hd4) ≤
          624 * (hn1 * 349 ^ a1) * (hn2 * 353 ^ a2) * (hn3 * 359 ^ a3) * (hn4 * p4 ^ a4) := by
        rw [hsig_eq]
        calc 624 * sigma 1 (349 ^ a1) * sigma 1 (353 ^ a2) * sigma 1 (359 ^ a3) *
              sigma 1 (p4 ^ a4) * (hd1 * hd2 * hd3 * hd4)
            = 624 * (hd1 * sigma 1 (349 ^ a1)) * (hd2 * sigma 1 (353 ^ a2)) *
              (hd3 * sigma 1 (359 ^ a3)) * (hd4 * sigma 1 (p4 ^ a4)) := by ring
          _ ≤ 624 * (hn1 * 349 ^ a1) * (hn2 * 353 ^ a2) * (hn3 * 359 ^ a3) * (hn4 * p4 ^ a4) := by
              gcongr
      have h3 : 624 * (hn1 * 349 ^ a1) * (hn2 * 353 ^ a2) * (hn3 * 359 ^ a3) * (hn4 * p4 ^ a4) ≤
          2 * n * (hd1 * hd2 * hd3 * hd4) := by
        have hdef' : 624 * hn1 * hn2 * hn3 * hn4 ≤ 630 * hd1 * hd2 * hd3 * hd4 := by
          change 104 * hn1 * hn2 * hn3 * hn4 ≤ 105 * hd1 * hd2 * hd3 * hd4 at hdef
          calc 624 * hn1 * hn2 * hn3 * hn4
              = 6 * (104 * hn1 * hn2 * hn3 * hn4) := by ring
            _ ≤ 6 * (105 * hd1 * hd2 * hd3 * hd4) := Nat.mul_le_mul_left 6 hdef
            _ = 630 * hd1 * hd2 * hd3 * hd4 := by ring
        calc 624 * (hn1 * 349 ^ a1) * (hn2 * 353 ^ a2) * (hn3 * 359 ^ a3) * (hn4 * p4 ^ a4)
            = (624 * hn1 * hn2 * hn3 * hn4) * (349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) := by ring
          _ ≤ (630 * hd1 * hd2 * hd3 * hd4) * (349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) := by
              gcongr
          _ = 2 * n * (hd1 * hd2 * hd3 * hd4) := by simp only [n]; ring
      omega
    · set ld1 := if b1 then 349 * 349 else 349
      set ld2 := if b2 then 353 * 353 else 353
      set ld3 := if b3 then 359 * 359 else 359
      set ld4 := if b4 then p4 * p4 else p4
      set ln1 := if b1 then 349 * 349 + 349 + 1 else 349 + 1
      set ln2 := if b2 then 353 * 353 + 353 + 1 else 353 + 1
      set ln3 := if b3 then 359 * 359 + 359 + 1 else 359 + 1
      set ln4 := if b4 then p4 * p4 + p4 + 1 else p4 + 1
      have hld_pos : 0 < ld1 * ld2 * ld3 * ld4 := by
        have h1 : 0 < ld1 := by dsimp [ld1]; split_ifs <;> omega
        have h2 : 0 < ld2 := by dsimp [ld2]; split_ifs <;> omega
        have h3 : 0 < ld3 := by dsimp [ld3]; split_ifs <;> omega
        have h4 : 0 < ld4 := by
          dsimp [ld4]; split_ifs
          · exact Nat.mul_pos hp4.pos hp4.pos
          · exact hp4.pos
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
      have hok' : 2000001 * 315 * ld1 * ld2 * ld3 * ld4 ≤ 1000000 * 624 * ln1 * ln2 * ln3 * ln4 := by
        change 2000001 * 105 * ld1 * ld2 * ld3 * ld4 ≤ 1000000 * 208 * ln1 * ln2 * ln3 * ln4 at hok
        calc 2000001 * 315 * ld1 * ld2 * ld3 * ld4
            = 3 * (2000001 * 105 * ld1 * ld2 * ld3 * ld4) := by ring
          _ ≤ 3 * (1000000 * 208 * ln1 * ln2 * ln3 * ln4) := Nat.mul_le_mul_left 3 hok
          _ = 1000000 * 624 * ln1 * ln2 * ln3 * ln4 := by ring
      have hmul : (ld1 * ld2 * ld3 * ld4) * (2000001 * n) ≤
          (ld1 * ld2 * ld3 * ld4) * (1000000 * sigma 1 n) := by
        calc (ld1 * ld2 * ld3 * ld4) * (2000001 * n)
            = (2000001 * 315 * ld1 * ld2 * ld3 * ld4) *
              (349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) := by simp only [n]; ring
          _ ≤ (1000000 * 624 * ln1 * ln2 * ln3 * ln4) *
              (349 ^ a1 * 353 ^ a2 * 359 ^ a3 * p4 ^ a4) := by gcongr
          _ = 1000000 * 624 * (ln1 * 349 ^ a1) * (ln2 * 353 ^ a2) *
              (ln3 * 359 ^ a3) * (ln4 * p4 ^ a4) := by ring
          _ ≤ 1000000 * 624 * (ld1 * sigma 1 (349 ^ a1)) * (ld2 * sigma 1 (353 ^ a2)) *
              (ld3 * sigma 1 (359 ^ a3)) * (ld4 * sigma 1 (p4 ^ a4)) := by gcongr
          _ = (ld1 * ld2 * ld3 * ld4) * (1000000 * sigma 1 n) := by rw [hsig_eq]; ring
      exact (mul_le_mul_iff_right₀ hld_pos).mp hmul

/-- Reachability of `r + a*p1 + b*p2 + c*p3` inside `n.properDivisors` whenever `r ∈ S(315)` and
`a, b, c ∈ S(315.properDivisors)`. -/
private lemma reach_lincomb {n p1 p2 p3 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (h107 : 107 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hdvd : 315 * p1 * p2 * p3 ∣ n) (hlt : 315 * p1 * p2 * p3 < n)
    {r a b c : ℕ}
    (hr : r ≤ 624 ∧ r ≠ 2 ∧ r ≠ 307 ∧ r ≠ 310 ∧ r ≠ 311 ∧ r ≠ 312 ∧ r ≠ 313 ∧ r ≠ 314 ∧ r ≠ 317 ∧ r ≠ 622)
    (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 306) ∨ a = 308 ∨ a = 309)
    (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 306) ∨ b = 308 ∨ b = 309)
    (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 306) ∨ c = 308 ∨ c = 309) :
    Reach n.properDivisors (r + a * p1 + b * p2 + c * p3) := by
  have hc1 := coprime_315_of_prime_ge hp1 h107
  have hc2 := coprime_315_of_prime_ge hp2 (by omega)
  have hc3 := coprime_315_of_prime_ge hp3 (by omega)
  have hc12 : p1.Coprime p2 := hp1.coprime_iff_not_dvd.mpr (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h; omega)
  have hc13 : p1.Coprime p3 := hp1.coprime_iff_not_dvd.mpr (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp1 hp3).mp h; omega)
  have hc23 : p2.Coprime p3 := hp2.coprime_iff_not_dvd.mpr (fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp2 hp3).mp h; omega)
  set D := (315 : ℕ).divisors
  set P := (315 : ℕ).properDivisors
  have hd_disj (q : ℕ) (hq : q.Prime) (hc : (315 : ℕ).Coprime q) :
      Disjoint D (P.image (· * q)) := by
    rw [Finset.disjoint_left]
    intro d hd hb
    rw [Nat.mem_divisors] at hd; rw [Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    exact hq.not_dvd_one (Nat.dvd_gcd dvd_rfl (dvd_trans ⟨k, mul_comm k q⟩ hd.1) |>.trans
      (by rw [hc.symm.gcd_eq_one]))
  have hb_disj (q r : ℕ) (hq : q.Prime) (hr' : r.Prime) (hcr : (315 : ℕ).Coprime r)
      (hcqr : q.Coprime r) : Disjoint (P.image (· * q)) (P.image (· * r)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨u, hu, rfl⟩ := h1; obtain ⟨v, _, huv⟩ := h2
    have hr_u : r ∣ u := hcqr.symm.dvd_of_dvd_mul_right ⟨v, by rw [← huv, mul_comm]⟩
    exact hr'.not_dvd_one (Nat.dvd_gcd dvd_rfl (hr_u.trans (Nat.mem_properDivisors.mp hu).1) |>.trans
      (by rw [hcr.symm.gcd_eq_one]))
  have h1 := reach_union_disj (hd_disj p1 hp1 hc1) (reach_315_div hr.1 hr.2)
    (reach_scale hp1.pos (reach_315_proper ha))
  have h2 := reach_union_disj
    (Finset.disjoint_union_left.mpr ⟨hd_disj p2 hp2 hc2, hb_disj p1 p2 hp1 hp2 hc2 hc12⟩)
    h1 (reach_scale hp2.pos (reach_315_proper hb))
  have h3 := reach_union_disj
    (Finset.disjoint_union_left.mpr ⟨
      Finset.disjoint_union_left.mpr ⟨hd_disj p3 hp3 hc3, hb_disj p1 p3 hp1 hp3 hc3 hc13⟩,
      hb_disj p2 p3 hp2 hp3 hc3 hc23⟩)
    h2 (reach_scale hp3.pos (reach_315_proper hc))
  refine reach_mono ?_ h3
  intro d hd
  simp only [D, P, Finset.mem_union, Finset.mem_image,
    Nat.mem_divisors, Nat.mem_properDivisors] at hd ⊢
  have h315p_pos : 0 < 315 * p1 * p2 * p3 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp1.pos) hp2.pos) hp3.pos
  have hdiv_lt (x : ℕ) (hx : x ∣ 315 * p1 * p2 * p3) : x ∣ n ∧ x < n :=
    ⟨hx.trans hdvd, lt_of_le_of_lt (Nat.le_of_dvd h315p_pos hx) hlt⟩
  rcases hd with ((⟨hd, _⟩ | ⟨u, ⟨hu, _⟩, rfl⟩) | ⟨u, ⟨hu, _⟩, rfl⟩) | ⟨u, ⟨hu, _⟩, rfl⟩
  · exact hdiv_lt d (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd p1) p2) p3)
  · exact hdiv_lt (u * p1) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_right hu p1) p2) p3)
  · obtain ⟨k, hk⟩ := hu
    exact hdiv_lt (u * p2) ⟨k * p1 * p3, by rw [hk]; ring⟩
  · obtain ⟨k, hk⟩ := hu
    exact hdiv_lt (u * p3) ⟨k * p1 * p2, by rw [hk]; ring⟩

private def isGood315 (r : ℕ) : Bool :=
  r ≤ 624 && r != 2 && r != 307 && r != 310 && r != 311 &&
  r != 312 && r != 313 && r != 314 && r != 317 && r != 622

private def sub2cCheck : Bool :=
  [613, 617, 619, 631].all fun p3 =>
    (List.range 9).all fun mi =>
      let m := mi + 3
      let rs := if m % 2 == 1 then [307, 311, 313, 317] else [310, 312, 314]
      rs.all fun r =>
        let x := m * 311 + r
        let tries : List (ℕ × ℕ × ℕ) :=
          [(m - 6, 6, 0), (0, m, 0), (1, m - 1, 0), (m - 3, 3, 0), (m - 2, 0, 1),
           (m - 2, 1, 1), (m - 3, 1, 1), (m - 3, 0, 1), (0, 0, 1), (m + 1, 0, 0)]
        tries.any fun (a, b, c) =>
          a != 2 && b != 2 && c != 2 && a * 311 + b * 313 + c * p3 ≤ x &&
          isGood315 (x - (a * 311 + b * 313 + c * p3))

private lemma sub2cCheck_ok : sub2cCheck = true := by decide

private def m2CornerCheck : Bool :=
  [311, 313, 317, 331].all fun p1 =>
    [313, 317, 331, 337, 347, 349, 353].all fun p2 =>
      if p1 + 2 ≤ p2 then
        [617, 619, 631].all fun p3 =>
          if p1 + 306 ≤ p3 then
            [310, 312, 314].all fun r =>
              let x := p1 + p2 + r
              if x ≤ 3 * p1 + 2 && x % 12 == 6 then
                [(0, 0, 1), (3, 0, 0)].any fun (a, b, c) =>
                  a * p1 + b * p2 + c * p3 ≤ x &&
                  isGood315 (x - (a * p1 + b * p2 + c * p3))
              else true
          else true
      else true

private lemma m2CornerCheck_ok : m2CornerCheck = true := by decide

private lemma reach_small_regime2_case1 {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hlo1 : 311 ≤ p1) (hhi1 : p1 ≤ 401)
    (h12 : p1 + 2 ≤ p2) (hhi2 : p2 ≤ 474)
    (h23 : p2 + 2 ≤ p3) (hhi3 : p3 ≤ 640)
    (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hab : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant)
    (hdvd3 : 315 * p1 * p2 * p3 ∣ 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hlt3 : 315 * p1 * p2 * p3 < 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    {E : ℕ} (hE_eq : E = sigma 1 (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) -
      2 * (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hEmod : E % 12 = 6) (hE625 : 625 ≤ E) (hE719 : E ≤ 719) :
    Reach (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors E := by
  set n := 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have htry (a b c : ℕ)
      (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 306) ∨ a = 308 ∨ a = 309)
      (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 306) ∨ b = 308 ∨ b = 309)
      (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 306) ∨ c = 308 ∨ c = 309)
      (hle : a * p1 + b * p2 + c * p3 ≤ E)
      (hr : E - (a * p1 + b * p2 + c * p3) ≤ 624 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 2 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 307 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 310 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 311 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 312 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 313 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 314 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 317 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 622) : Reach n.properDivisors E := by
    have h := reach_lincomb hp1 hp2 hp3 (by omega) (by omega) (by omega) hdvd3 hlt3 hr ha hb hc
    have heq : E - (a * p1 + b * p2 + c * p3) + a * p1 + b * p2 + c * p3 = E := by omega
    rwa [heq] at h
  have hodd1 : p1 % 2 = 1 := by rcases hp1.eq_two_or_odd with h | h <;> omega
  have hodd2 : p2 % 2 = 1 := by rcases hp2.eq_two_or_odd with h | h <;> omega
  have hodd3 : p3 % 2 = 1 := by rcases hp3.eq_two_or_odd with h | h <;> omega
  have hE_cases : E = 630 ∨ E = 642 ∨ E = 654 ∨ E = 666 ∨ E = 678 ∨ E = 690 ∨ E = 702 ∨ E = 714 := by
    omega
  by_cases h1 : E - p1 ≠ 307 ∧ E - p1 ≠ 311 ∧ E - p1 ≠ 313 ∧ E - p1 ≠ 317
  · clear hE_cases; exact htry 1 0 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega)
  by_cases h2 : E - p2 ≠ 307 ∧ E - p2 ≠ 311 ∧ E - p2 ≠ 313 ∧ E - p2 ≠ 317
  · clear hE_cases h1; exact htry 0 1 0 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega)
  by_cases h3 : p3 + 3 ≤ E ∧ E - p3 ≠ 307 ∧ E - p3 ≠ 311 ∧ E - p3 ≠ 313 ∧ E - p3 ≠ 317
  · clear hE_cases h1 h2; exact htry 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) (by omega)
  by_cases h12sum : p1 + p2 = E
  · clear hE_cases h1 h2 h3; exact htry 1 1 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega)
  have hnot4 (x : ℕ) (h : ¬ (x ≠ 307 ∧ x ≠ 311 ∧ x ≠ 313 ∧ x ≠ 317)) :
      x = 307 ∨ x = 311 ∨ x = 313 ∨ x = 317 := by
    by_contra hc; push Not at hc; exact h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have h1' := hnot4 (E - p1) h1
  have h2' := hnot4 (E - p2) h2
  clear h1 h2
  have hp1_in : p1 = E - 307 ∨ p1 = E - 311 ∨ p1 = E - 313 ∨ p1 = E - 317 := by
    clear hE_cases h2' h3; rcases h1' with h | h | h | h <;> omega
  have hp2_in : p2 = E - 307 ∨ p2 = E - 311 ∨ p2 = E - 313 ∨ p2 = E - 317 := by
    clear hE_cases h1' h3 hp1_in; rcases h2' with h | h | h | h <;> omega
  have h3' (hE643 : 643 ≤ E) : p3 = E - 307 ∨ p3 = E - 311 ∨ p3 = E - 313 ∨ p3 = E - 317 := by
    have h3a : E - p3 = 307 ∨ E - p3 = 311 ∨ E - p3 = 313 ∨ E - p3 = 317 :=
      hnot4 (E - p3) (fun h => h3 ⟨by clear hE_cases h1' h2' h3 hp1_in hp2_in; omega, h⟩)
    clear hE_cases h1' h2' h3 hp1_in hp2_in
    rcases h3a with h | h | h | h <;> omega
  clear h1' h2' h3
  rcases hE_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- E = 630: primes in {313, 317, 319, 323} are {313, 317} → p1 + p2 = 630
    clear h3'
    have h1n : p1 ≠ 319 ∧ p1 ≠ 323 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 319 ∧ p2 ≠ 323 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have hp1_2 : p1 = 313 ∨ p1 = 317 := by clear hp2_in h2n; omega
    have hp2_2 : p2 = 313 ∨ p2 = 317 := by clear hp1_in h1n hp1_2; omega
    clear hp1_in hp2_in; omega
  · -- E = 642: primes in {325, 329, 331, 335} only {331}
    clear h3'
    have h1n : p1 ≠ 325 ∧ p1 ≠ 329 ∧ p1 ≠ 335 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num),
       fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 325 ∧ p2 ≠ 329 ∧ p2 ≠ 335 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num),
       fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have hp1_1 : p1 = 331 := by clear hp2_in h2n; omega
    have hp2_1 : p2 = 331 := by clear hp1_in h1n hp1_1; omega
    clear hp1_in hp2_in; omega
  · -- E = 654: primes in {337, 341, 343, 347} only {337, 347}
    have hp3_in := h3' (by omega); clear h3'
    have h1n : p1 ≠ 341 ∧ p1 ≠ 343 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 341 ∧ p2 ≠ 343 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have h3n : p3 ≠ 341 ∧ p3 ≠ 343 :=
      ⟨fun h => absurd (h ▸ hp3) (by norm_num), fun h => absurd (h ▸ hp3) (by norm_num)⟩
    have hp1_2 : p1 = 337 ∨ p1 = 347 := by clear hp2_in hp3_in h2n h3n; omega
    have hp2_2 : p2 = 337 ∨ p2 = 347 := by clear hp1_in hp3_in h1n h3n hp1_2; omega
    have hp3_2 : p3 = 337 ∨ p3 = 347 := by clear hp1_in hp2_in h1n h2n hp1_2 hp2_2; omega
    clear hp1_in hp2_in hp3_in; omega
  · -- E = 666: ONLY (p1, p2, p3) = (349, 353, 359)!
    have hp3_in := h3' (by omega); clear h3'
    have h1n : p1 ≠ 355 := fun h => absurd (h ▸ hp1) (by norm_num)
    have h2n : p2 ≠ 355 := fun h => absurd (h ▸ hp2) (by norm_num)
    have h3n : p3 ≠ 355 := fun h => absurd (h ▸ hp3) (by norm_num)
    have hp1_3 : p1 = 349 ∨ p1 = 353 ∨ p1 = 359 := by clear hp2_in hp3_in h2n h3n; omega
    have hp2_3 : p2 = 349 ∨ p2 = 353 ∨ p2 = 359 := by clear hp1_in hp3_in h1n h3n hp1_3; omega
    have hp3_3 : p3 = 349 ∨ p3 = 353 ∨ p3 = 359 := by clear hp1_in hp2_in h1n h2n hp1_3 hp2_3; omega
    clear hp1_in hp2_in hp3_in h1n h2n h3n h12sum
    have htrip : p1 = 349 ∧ p2 = 353 ∧ p3 = 359 := by omega
    clear hp1_3 hp2_3 hp3_3
    rcases htrip with ⟨rfl, rfl, rfl⟩
    by_cases hp4_small : p4 ≤ 663
    · have hdisj4 : Disjoint (315 : ℕ).properDivisors {p4} := by
        rw [Finset.disjoint_singleton_right, Nat.mem_properDivisors]
        intro h; have := Nat.le_of_dvd (by omega) h.1; omega
      have hr1 : Reach (315 : ℕ).properDivisors (666 - p4) :=
        reach_315_proper (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      have hr2 : Reach ({p4} : Finset ℕ) p4 := reach_singleton (Finset.mem_singleton_self p4)
      have hu := reach_union_disj hdisj4 hr1 hr2
      rw [show 666 - p4 + p4 = 666 by omega] at hu
      refine reach_mono ?_ hu
      intro d hd
      simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_properDivisors] at hd ⊢
      rcases hd with ⟨hdvd, _⟩ | hd_eq
      · have h315_lt : 315 < n := lt_of_lt_of_le (by omega : 315 < 315 * 349 * 353 * 359) hlt3.le
        exact ⟨(dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd 349) 353) 359).trans hdvd3,
          lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) h315_lt⟩
      · rw [hd_eq]
        have hp4_dvd : p4 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p4 (by omega)) _
        exact ⟨hp4_dvd, by
          have h1 : 349 ≤ 349 ^ a1 := le_self_pow₀ (by omega) (by omega)
          have h2 : 1 ≤ 353 ^ a2 := Nat.one_le_pow _ _ (by omega)
          have h3 : 1 ≤ 359 ^ a3 := Nat.one_le_pow _ _ (by omega)
          have h4 : p4 ≤ p4 ^ a4 := le_self_pow₀ hp4.one_lt.le (by omega)
          have hle : 315 * 349 * 1 * 1 * p4 ≤ n := by simp only [n]; gcongr
          omega⟩
    · have hp4_gt : 666 < p4 := by
        have : p4 ≠ 664 ∧ p4 ≠ 665 ∧ p4 ≠ 666 :=
          ⟨fun h => absurd (h ▸ hp4) (by norm_num),
           fun h => absurd (h ▸ hp4) (by norm_num),
           fun h => absurd (h ▸ hp4) (by norm_num)⟩
        omega
      exact absurd hE_eq.symm (not_excess_666_349 hp4 hp4_gt ha1 ha2 ha3 ha4 hab)
  · -- E = 678: primes in {361, 365, 367, 371} only {367}
    clear h3'
    have h1n : p1 ≠ 361 ∧ p1 ≠ 365 ∧ p1 ≠ 371 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num),
       fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 361 ∧ p2 ≠ 365 ∧ p2 ≠ 371 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num),
       fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have hp1_1 : p1 = 367 := by clear hp2_in h2n; omega
    have hp2_1 : p2 = 367 := by clear hp1_in h1n hp1_1; omega
    clear hp1_in hp2_in; omega
  · -- E = 690: ONLY (p1, p2, p3) = (373, 379, 383), and p4 ≤ 614!
    have hp3_in := h3' (by omega); clear h3'
    have h1n : p1 ≠ 377 := fun h => absurd (h ▸ hp1) (by norm_num)
    have h2n : p2 ≠ 377 := fun h => absurd (h ▸ hp2) (by norm_num)
    have h3n : p3 ≠ 377 := fun h => absurd (h ▸ hp3) (by norm_num)
    have hp1_3 : p1 = 373 ∨ p1 = 379 ∨ p1 = 383 := by clear hp2_in hp3_in h2n h3n; omega
    have hp2_3 : p2 = 373 ∨ p2 = 379 ∨ p2 = 383 := by clear hp1_in hp3_in h1n h3n hp1_3; omega
    have hp3_3 : p3 = 373 ∨ p3 = 379 ∨ p3 = 383 := by clear hp1_in hp2_in h1n h2n hp1_3 hp2_3; omega
    clear hp1_in hp2_in hp3_in h1n h2n h3n h12sum
    have htrip : p1 = 373 ∧ p2 = 379 ∧ p3 = 383 := by omega
    clear hp1_3 hp2_3 hp3_3
    rcases htrip with ⟨rfl, rfl, rfl⟩
    have hineq := four_prime_abundancy_ineq hp1 hp2 hp3 hp4 (by omega) (by omega) h34 (by omega) hab
    have hp4_le : p4 ≤ 614 := by
      by_contra! hgt614
      have h := four_prime_bound_eval hineq (b1 := 373) (b2 := 379) (b3 := 383) (b4 := 615)
        (by omega) le_rfl (by omega) le_rfl (by omega) le_rfl (by omega) (by omega)
      norm_num at h
    have hdisj4 : Disjoint (315 : ℕ).properDivisors {p4} := by
      rw [Finset.disjoint_singleton_right, Nat.mem_properDivisors]
      intro h; have := Nat.le_of_dvd (by omega) h.1; omega
    have hr1 : Reach (315 : ℕ).properDivisors (690 - p4) :=
      reach_315_proper (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hr2 : Reach ({p4} : Finset ℕ) p4 := reach_singleton (Finset.mem_singleton_self p4)
    have hu := reach_union_disj hdisj4 hr1 hr2
    rw [show 690 - p4 + p4 = 690 by omega] at hu
    refine reach_mono ?_ hu
    intro d hd
    simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_properDivisors] at hd ⊢
    rcases hd with ⟨hdvd, _⟩ | hd_eq
    · have h315_lt : 315 < n := lt_of_lt_of_le (by omega : 315 < 315 * 373 * 379 * 383) hlt3.le
      exact ⟨(dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd 373) 379) 383).trans hdvd3,
        lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) h315_lt⟩
    · rw [hd_eq]
      have hp4_dvd : p4 ∣ n := dvd_mul_of_dvd_right (dvd_pow_self p4 (by omega)) _
      exact ⟨hp4_dvd, by
        have h1 : 373 ≤ 373 ^ a1 := le_self_pow₀ (by omega) (by omega)
        have h2 : 1 ≤ 379 ^ a2 := Nat.one_le_pow _ _ (by omega)
        have h3 : 1 ≤ 383 ^ a3 := Nat.one_le_pow _ _ (by omega)
        have h4 : p4 ≤ p4 ^ a4 := le_self_pow₀ hp4.one_lt.le (by omega)
        have hle : 315 * 373 * 1 * 1 * p4 ≤ n := by simp only [n]; gcongr
        omega⟩
  · -- E = 702: primes in {385, 389, 391, 395} only {389}
    clear h3'
    have h1n : p1 ≠ 385 ∧ p1 ≠ 391 ∧ p1 ≠ 395 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num),
       fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 385 ∧ p2 ≠ 391 ∧ p2 ≠ 395 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num),
       fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have hp1_1 : p1 = 389 := by clear hp2_in h2n; omega
    have hp2_1 : p2 = 389 := by clear hp1_in h1n hp1_1; omega
    clear hp1_in hp2_in; omega
  · -- E = 714: primes in {397, 401, 403, 407} only {397, 401}
    have hp3_in := h3' (by omega); clear h3'
    have h1n : p1 ≠ 403 ∧ p1 ≠ 407 :=
      ⟨fun h => absurd (h ▸ hp1) (by norm_num), fun h => absurd (h ▸ hp1) (by norm_num)⟩
    have h2n : p2 ≠ 403 ∧ p2 ≠ 407 :=
      ⟨fun h => absurd (h ▸ hp2) (by norm_num), fun h => absurd (h ▸ hp2) (by norm_num)⟩
    have h3n : p3 ≠ 403 ∧ p3 ≠ 407 :=
      ⟨fun h => absurd (h ▸ hp3) (by norm_num), fun h => absurd (h ▸ hp3) (by norm_num)⟩
    have hp1_2 : p1 = 397 ∨ p1 = 401 := by clear hp2_in hp3_in h2n h3n; omega
    have hp2_2 : p2 = 397 ∨ p2 = 401 := by clear hp1_in hp3_in h1n h3n hp1_2; omega
    have hp3_2 : p3 = 397 ∨ p3 = 401 := by clear hp1_in hp2_in h1n h2n hp1_2 hp2_2; omega
    clear hp1_in hp2_in hp3_in; omega

private lemma reach_small_regime2_case2_m3 {n p1 p2 p3 E : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hlo1 : 311 ≤ p1) (hhi1 : p1 ≤ 401)
    (h12 : p1 + 2 ≤ p2) (hhi2 : p2 ≤ 474)
    (h23 : p2 + 2 ≤ p3) (hhi3 : p3 ≤ 640)
    (hodd1 : p1 % 2 = 1) (hodd2 : p2 % 2 = 1) (hodd3 : p3 % 2 = 1)
    (hp31_ge6 : p1 + 6 ≤ p3)
    (hdvd3 : 315 * p1 * p2 * p3 ∣ n) (hlt3 : 315 * p1 * p2 * p3 < n)
    (hEmod : E % 12 = 6) (hE_gt : 3 * p1 + 2 < E) (hElt : E < 3612) :
    Reach n.properDivisors E := by
  have htry (a b c : ℕ)
      (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 306) ∨ a = 308 ∨ a = 309)
      (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 306) ∨ b = 308 ∨ b = 309)
      (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 306) ∨ c = 308 ∨ c = 309)
      (hle : a * p1 + b * p2 + c * p3 ≤ E)
      (hr : E - (a * p1 + b * p2 + c * p3) ≤ 624 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 2 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 307 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 310 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 311 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 312 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 313 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 314 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 317 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 622) : Reach n.properDivisors E := by
    have h := reach_lincomb hp1 hp2 hp3 (by omega) (by omega) (by omega) hdvd3 hlt3 hr ha hb hc
    have heq : E - (a * p1 + b * p2 + c * p3) + a * p1 + b * p2 + c * p3 = E := by omega
    rwa [heq] at h
  set m := (E - 3) / p1
  have hm_lo : m * p1 ≤ E - 3 := Nat.div_mul_le_self (E - 3) p1
  have hm_hi : E - 3 < m * p1 + p1 := Nat.lt_div_mul_add (a := E - 3) hp1.pos
  have hm_ge3 : 3 ≤ m := (Nat.le_div_iff_mul_le hp1.pos).mpr (by omega)
  have hm_le11 : m ≤ 11 := by
    have : m < 12 := (Nat.div_lt_iff_lt_mul hp1.pos).mpr (by omega)
    omega
  set r := E - m * p1
  have hr_lo : 3 ≤ r := by omega
  have hr_hi : r ≤ 403 := by omega
  by_cases hr_ok : r ≠ 307 ∧ r ≠ 310 ∧ r ≠ 311 ∧ r ≠ 312 ∧ r ≠ 313 ∧ r ≠ 314 ∧ r ≠ 317
  · exact htry m 0 0 (by omega) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega)
  have hr_bad : r = 307 ∨ r = 310 ∨ r = 311 ∨ r = 312 ∨ r = 313 ∨ r = 314 ∨ r = 317 := by
    by_contra hc; push Not at hc
    exact hr_ok ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  clear hr_ok
  have hr_307 : 307 ≤ r ∧ r ≤ 317 := by
    rcases hr_bad with h | h | h | h | h | h | h <;> omega
  -- Case A: 12 ≤ p2 - p1
  by_cases h12_12 : 12 ≤ p2 - p1
  · clear hr_bad
    by_cases hm4 : 4 ≤ m
    · have hshift : (m - 1) * p1 + p2 = m * p1 + (p2 - p1) := by
        have : (m - 1) * p1 + p1 = m * p1 := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact htry (m - 1) 1 0 (by omega) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega)
    · have hm3 : m = 3 := by omega
      have hm3_eq : m * p1 = 3 * p1 := by rw [hm3]
      by_cases h12_101 : p2 - p1 ≤ 101
      · exact htry 0 3 0 (Or.inl rfl) (by omega) (Or.inl rfl) (by omega) (by omega)
      · exact htry 1 1 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl)
          (by omega) (by omega)
  have h12_le10 : p2 - p1 ≤ 10 := by omega
  clear h12_12
  -- Case B: p2 - p1 ≤ 10, and 12 ≤ p3 - p1 ≤ 299
  by_cases h13_mid : 12 ≤ p3 - p1 ∧ p3 - p1 ≤ 299
  · clear hr_bad
    by_cases hm4 : 4 ≤ m
    · have hshift : (m - 1) * p1 + p3 = m * p1 + (p3 - p1) := by
        have : (m - 1) * p1 + p1 = m * p1 := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact htry (m - 1) 0 1 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · have hm3 : m = 3 := by omega
      have hm3_eq : m * p1 = 3 * p1 := by rw [hm3]
      by_cases h13_101 : p3 - p1 ≤ 101
      · exact htry 0 0 3 (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
      · exact htry 1 0 1 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl))
          (by omega) (by omega)
  -- Case C: p2 - p1 ≤ 10 and p3 - p1 ≤ 10 (so 6 ≤ p3 - p1 ≤ 10)
  by_cases h13_small : p3 - p1 ≤ 10
  · clear h13_mid
    by_cases hmeven : m % 2 = 0
    · have hm4 : 4 ≤ m := by omega
      have hr_even : r % 2 = 0 := by
        have : (m * p1) % 2 = 0 := by rw [Nat.mul_mod, hmeven]; simp
        omega
      have hr_310 : 310 ≤ r ∧ r ≤ 314 := by
        rcases hr_bad with h | h | h | h | h | h | h <;> omega
      clear hr_bad
      have hshift : (m - 1) * p1 + p3 = m * p1 + (p3 - p1) := by
        have : (m - 1) * p1 + p1 = m * p1 := by
          rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
        omega
      exact htry (m - 1) 0 1 (by omega) (Or.inl rfl) (Or.inr (Or.inl rfl)) (by omega) (by omega)
    · clear hr_bad
      by_cases hm5 : m = 5
      · have hm5_eq : m * p1 = 5 * p1 := by rw [hm5]
        exact htry 1 1 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by omega)
          (by omega) (by omega)
      · have hshift : (m - 3) * p1 + 3 * p3 = m * p1 + 3 * (p3 - p1) := by
          have : (m - 3) * p1 + 3 * p1 = m * p1 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact htry (m - 3) 0 3 (by omega) (Or.inl rfl) (by omega) (by omega) (by omega)
  -- Case D: p2 - p1 ≤ 10 and 300 ≤ p3 - p1 ≤ 329 (so p1 ≤ 340, 611 ≤ p3 ≤ 640)
  · have h13_ge300 : 300 ≤ p3 - p1 := by omega
    clear h13_mid h13_small
    by_cases h12_ge4 : 4 ≤ p2 - p1
    · clear hr_bad
      by_cases hm5 : m = 5
      · have hm5_eq : m * p1 = 5 * p1 := by rw [hm5]
        exact htry 1 4 0 (Or.inr (Or.inl rfl)) (by omega) (Or.inl rfl) (by omega) (by omega)
      · have hshift : (m - 3) * p1 + 3 * p2 = m * p1 + 3 * (p2 - p1) := by
          have : (m - 3) * p1 + 3 * p1 = m * p1 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact htry (m - 3) 3 0 (by omega) (by omega) (Or.inl rfl) (by omega) (by omega)
    · have hp2_eq : p2 = p1 + 2 := by omega
      have hp1_311 : p1 = 311 := by
        have hle : p1 ≤ 340 := by omega
        interval_cases p1 <;> first
          | rfl
          | (exfalso; revert hp1; norm_num; done)
          | (exfalso; have hp2' := hp2_eq ▸ hp2; revert hp2'; norm_num)
      subst hp1_311
      have hp2_313 : p2 = 313 := by omega
      subst hp2_313
      have hp3_mem : p3 ∈ ([613, 617, 619, 631] : List ℕ) := by
        have hge : 611 ≤ p3 := by omega
        interval_cases p3 <;> first | (simp; done) | (exfalso; revert hp3; norm_num)
      have hchk := sub2cCheck_ok
      unfold sub2cCheck at hchk
      simp only [List.all_eq_true, List.mem_range] at hchk
      have hc := hchk p3 hp3_mem (m - 3) (by omega)
      have hmi : m - 3 + 3 = m := by omega
      rw [hmi] at hc
      have hr_mem : r ∈ (if m % 2 == 1 then [307, 311, 313, 317] else [310, 312, 314]) := by
        by_cases hmo : m % 2 = 1
        · simp only [hmo, beq_self_eq_true, ite_true, List.mem_cons, List.not_mem_nil, or_false]
          have : (m * 311) % 2 = 1 := by rw [Nat.mul_mod, hmo]
          have hr_odd : r % 2 = 1 := by omega
          rcases hr_bad with h | h | h | h | h | h | h <;> omega
        · have hme : m % 2 = 0 := by omega
          simp only [hme, show (0 == 1) = false by decide, Bool.false_eq_true, ite_false,
            List.mem_cons, List.not_mem_nil, or_false]
          have : (m * 311) % 2 = 0 := by rw [Nat.mul_mod, hme]
          have hr_even : r % 2 = 0 := by omega
          rcases hr_bad with h | h | h | h | h | h | h <;> omega
      clear hr_bad
      have hcr := hc r hr_mem
      have hxE : m * 311 + r = E := by omega
      rw [hxE] at hcr
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcr
      obtain ⟨⟨a, b, c⟩, hmem, ⟨⟨⟨ha2, hb2⟩, hc2⟩, hle⟩, hgood⟩ := hcr
      dsimp only at ha2 hb2 hc2 hle hgood
      unfold isGood315 at hgood
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hgood
      have habc_le : a ≤ 306 ∧ b ≤ 306 ∧ c ≤ 306 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
      exact htry a b c (by omega) (by omega) (by omega) hle (by omega)

private lemma reach_small_regime2_case2 {n p1 p2 p3 E : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hlo1 : 311 ≤ p1) (hhi1 : p1 ≤ 401)
    (h12 : p1 + 2 ≤ p2) (hhi2 : p2 ≤ 474)
    (h23 : p2 + 2 ≤ p3) (hhi3 : p3 ≤ 640)
    (hdvd3 : 315 * p1 * p2 * p3 ∣ n) (hlt3 : 315 * p1 * p2 * p3 < n)
    (hEmod : E % 12 = 6) (hE720 : 720 ≤ E) (hElt : E < 3612) :
    Reach n.properDivisors E := by
  have htry (a b c : ℕ)
      (ha : a = 0 ∨ a = 1 ∨ (3 ≤ a ∧ a ≤ 306) ∨ a = 308 ∨ a = 309)
      (hb : b = 0 ∨ b = 1 ∨ (3 ≤ b ∧ b ≤ 306) ∨ b = 308 ∨ b = 309)
      (hc : c = 0 ∨ c = 1 ∨ (3 ≤ c ∧ c ≤ 306) ∨ c = 308 ∨ c = 309)
      (hle : a * p1 + b * p2 + c * p3 ≤ E)
      (hr : E - (a * p1 + b * p2 + c * p3) ≤ 624 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 2 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 307 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 310 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 311 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 312 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 313 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 314 ∧ E - (a * p1 + b * p2 + c * p3) ≠ 317 ∧
        E - (a * p1 + b * p2 + c * p3) ≠ 622) : Reach n.properDivisors E := by
    have h := reach_lincomb hp1 hp2 hp3 (by omega) (by omega) (by omega) hdvd3 hlt3 hr ha hb hc
    have heq : E - (a * p1 + b * p2 + c * p3) + a * p1 + b * p2 + c * p3 = E := by omega
    rwa [heq] at h
  have hodd1 : p1 % 2 = 1 := by rcases hp1.eq_two_or_odd with h | h <;> omega
  have hodd2 : p2 % 2 = 1 := by rcases hp2.eq_two_or_odd with h | h <;> omega
  have hodd3 : p3 % 2 = 1 := by rcases hp3.eq_two_or_odd with h | h <;> omega
  have hp31_ge6 : p1 + 6 ≤ p3 := by
    have h3_1 : p1 % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp1).mp (Nat.dvd_of_mod_eq_zero h); omega
    have h3_2 : p2 % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp2).mp (Nat.dvd_of_mod_eq_zero h); omega
    have h3_3 : p3 % 3 ≠ 0 := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp3).mp (Nat.dvd_of_mod_eq_zero h); omega
    have h6_1 : p1 % 6 = 1 ∨ p1 % 6 = 5 := by omega
    have h6_2 : p2 % 6 = 1 ∨ p2 % 6 = 5 := by omega
    have h6_3 : p3 % 6 = 1 ∨ p3 % 6 = 5 := by omega
    omega
  -- Subcase 2.1: E ≤ p1 + 621
  by_cases hE_p1 : E ≤ p1 + 621
  · exact htry 1 0 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega)
  -- Subcase 2.2: p1 + 622 ≤ E ≤ 3 * p1 + 2
  by_cases hE_m2 : E ≤ 3 * p1 + 2
  · by_cases h110 : E - (p1 + p2) ≠ 310 ∧ E - (p1 + p2) ≠ 312 ∧ E - (p1 + p2) ≠ 314
    · exact htry 1 1 0 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (by omega) (by omega)
    · by_cases h31 : p3 - p1 ≤ 304
      · exact htry 0 1 1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by omega) (by omega)
      · have hp1_le334 : p1 ≤ 334 := by omega
        have hp1_mem : p1 ∈ ([311, 313, 317, 331] : List ℕ) := by
          interval_cases p1 <;> first | (simp; done) | (exfalso; revert hp1; norm_num)
        have hp1_le331 : p1 ≤ 331 := by simp at hp1_mem; omega
        have hp2_le354 : p2 ≤ 354 := by omega
        have hp2_mem : p2 ∈ ([313, 317, 331, 337, 347, 349, 353] : List ℕ) := by
          have hge : 313 ≤ p2 := by omega
          interval_cases p2 <;> first | (simp; done) | (exfalso; revert hp2; norm_num)
        have hp3_mem : p3 ∈ ([617, 619, 631] : List ℕ) := by
          have hge : 617 ≤ p3 := by omega
          interval_cases p3 <;> first | (simp; done) | (exfalso; revert hp3; norm_num)
        set r := E - (p1 + p2)
        have hr_mem : r ∈ ([310, 312, 314] : List ℕ) := by simp; omega
        have hchk := m2CornerCheck_ok
        unfold m2CornerCheck at hchk
        simp only [List.all_eq_true] at hchk
        have hc := hchk p1 hp1_mem p2 hp2_mem
        simp only [h12, ite_true, List.all_eq_true] at hc
        have hc3 := hc p3 hp3_mem
        have h31_ge : p1 + 306 ≤ p3 := by omega
        simp only [h31_ge, ite_true, List.all_eq_true] at hc3
        have hcr := hc3 r hr_mem
        have hxr : p1 + p2 + r = E := by omega
        rw [hxr] at hcr
        have hcond : (decide (E ≤ 3 * p1 + 2) && (E % 12 == 6)) = true := by
          simp [hE_m2, hEmod]
        simp only [hcond, ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcr
        obtain ⟨⟨a, b, c⟩, hmem, hle, hgood⟩ := hcr
        unfold isGood315 at hgood
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hgood
        have hmem' : (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 3 ∧ b = 0 ∧ c = 0) := by simpa using hmem
        rcases hmem' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact htry 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hle (by omega)
        · exact htry 3 0 0 (by omega) (Or.inl rfl) (Or.inl rfl) hle (by omega)
  -- Subcase 2.3: 3 * p1 + 3 ≤ E < 3612
  · exact reach_small_regime2_case2_m3 hp1 hp2 hp3 hlo1 hhi1 h12 hhi2 h23 hhi3
      hodd1 hodd2 hodd3 hp31_ge6 hdvd3 hlt3 hEmod (by omega) hElt

/-- Every excess `E < 3612` (`E % 12 = 6`, `6 ≤ E`) in Regime 2 is reachable in `n.properDivisors`! -/
private lemma reach_small_regime2 {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hlo1 : 311 ≤ p1) (hhi1 : p1 ≤ 401)
    (h12 : p1 + 2 ≤ p2) (hhi2 : p2 ≤ 474)
    (h23 : p2 + 2 ≤ p3) (hhi3 : p3 ≤ 640)
    (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hab : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant)
    {E : ℕ} (hE_eq : E = sigma 1 (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) -
      2 * (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hE6 : 6 ≤ E) (hEmod : E % 12 = 6) (hElt : E < 3612) :
    Reach (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors E := by
  set n := 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hdvd3 : 315 * p1 * p2 * p3 ∣ n := by
    obtain ⟨k1, hk1⟩ := dvd_pow_self p1 (by omega : a1 ≠ 0)
    obtain ⟨k2, hk2⟩ := dvd_pow_self p2 (by omega : a2 ≠ 0)
    obtain ⟨k3, hk3⟩ := dvd_pow_self p3 (by omega : a3 ≠ 0)
    exact ⟨k1 * k2 * k3 * p4 ^ a4, by simp only [n]; rw [hk1, hk2, hk3]; ring⟩
  have hlt3 : 315 * p1 * p2 * p3 < n := by
    have h1 : p1 ≤ p1 ^ a1 := le_self_pow₀ hp1.one_lt.le (by omega)
    have h2 : p2 ≤ p2 ^ a2 := le_self_pow₀ hp2.one_lt.le (by omega)
    have h3 : p3 ≤ p3 ^ a3 := le_self_pow₀ hp3.one_lt.le (by omega)
    have h4 : 1 < p4 ^ a4 := one_lt_pow₀ hp4.one_lt (by omega)
    have hm : 315 * p1 * p2 * p3 ≤ 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by gcongr
    have hm_pos : 0 < 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp1.pos a1))
        (pow_pos hp2.pos a2)) (pow_pos hp3.pos a3)
    exact lt_of_le_of_lt hm (lt_mul_of_one_lt_right hm_pos h4)
  by_cases hE624 : E ≤ 624
  · simpa using reach_lincomb hp1 hp2 hp3 (by omega) (by omega) (by omega) hdvd3 hlt3
      (r := E) (a := 0) (b := 0) (c := 0) (by omega) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  by_cases hE719 : E ≤ 719
  · exact reach_small_regime2_case1 hp1 hp2 hp3 hp4 hlo1 hhi1 h12 hhi2 h23 hhi3 h34
      ha1 ha2 ha3 ha4 hab hdvd3 hlt3 hE_eq hEmod (by omega) hE719
  · exact reach_small_regime2_case2 hp1 hp2 hp3 hlo1 hhi1 h12 hhi2 h23 hhi3
      hdvd3 hlt3 hEmod (by omega) hElt

/- ### Part 7: `p4`-elimination and main proof -/

private lemma pseudoperfect_of_reach_excess {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    (hreach : Reach n.properDivisors (sigma 1 n - 2 * n)) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hreach
  have hgt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp hab
  refine ⟨hn, n.properDivisors \ T, sdiff_subset, ?_⟩
  have htot := Finset.sum_sdiff hT (f := fun d : ℕ => d)
  rw [sum_properDivisors_eq hn, hsum] at htot
  omega

/-- Eliminate `p4` given `Covers m3.properDivisors L` (for `L = 3` or `L = 3612`),
assuming `E < L` is handled separately. -/
private lemma reach_excess_of_covers_m3 {u p4 a4 L : ℕ}
    (hu : 0 < u) (hcop315 : (315 : ℕ).Coprime u)
    (hp4 : p4.Prime) (hcop4 : (315 * u).Coprime (p4 ^ a4)) (ha4 : 1 ≤ a4)
    (hdef : (315 * u).Deficient) (hab : (315 * u * p4 ^ a4).Abundant)
    (hLpos : 3 ≤ L) (hL_small : L ≤ 3612)
    (hLp4 : L ≤ p4 ∨ (L = 3612 ∧ 1000000000 ≤ 315 * u))
    (hcof : ∃ k > 0, sigma 1 (315 * u * p4 ^ a4) - 2 * (315 * u * p4 ^ a4) + k * p4 =
      sigma 1 (315 * u))
    (hcov : Covers (315 * u).properDivisors L)
    (hsmall_E : sigma 1 (315 * u * p4 ^ a4) - 2 * (315 * u * p4 ^ a4) < L →
      Reach (315 * u * p4 ^ a4).properDivisors
        (sigma 1 (315 * u * p4 ^ a4) - 2 * (315 * u * p4 ^ a4)))
    (h315_u : 315 * 107 * 109 * 113 ≤ 315 * u) :
    Reach (315 * u * p4 ^ a4).properDivisors
      (sigma 1 (315 * u * p4 ^ a4) - 2 * (315 * u * p4 ^ a4)) := by
  set m := 315 * u
  set n := m * p4 ^ a4
  set E := sigma 1 n - 2 * n
  set S := ∑ d ∈ m.properDivisors, d
  have hm_pos : 0 < m := Nat.mul_pos (by omega) hu
  have hp4_pow_gt : 1 < p4 ^ a4 := one_lt_pow₀ hp4.one_lt (by omega)
  have hS_eq : S = sigma 1 m - m := sum_properDivisors_eq hm_pos
  have hS_ge : 309 * u ≤ S := sum_properDivisors_ge_of_315_mul hu hcop315
  have hsig_ge : 624 * u ≤ sigma 1 m := sigma_ge_of_315_mul hu hcop315
  have hdef_lt : S < m := hdef
  have h3p4 : 3 * p4 < m := three_mul_p4_lt_m3 hu hcop315 hp4 hcop4 hdef hab
  have hmsub : m.divisors ⊆ n.properDivisors := divisors_subset_properDivisors_mul hm_pos hp4_pow_gt
  have hmpsub : m.properDivisors ⊆ n.properDivisors :=
    (Nat.properDivisors_subset_divisors).trans hmsub
  obtain ⟨k, hkpos, hk_eq⟩ := hcof
  have hE_hi : E + p4 ≤ sigma 1 m := by
    have : p4 ≤ k * p4 := Nat.le_mul_of_pos_left p4 hkpos
    omega
  -- Helper: combine T2 ⊆ m.properDivisors and T1 ⊆ m.properDivisors scaled by p4!
  have hdisj_p4 : Disjoint m.properDivisors (m.properDivisors.image (· * p4)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    rw [Nat.mem_properDivisors] at hd1; rw [Finset.mem_image] at hd2
    obtain ⟨t, _, rfl⟩ := hd2
    have hcop_p4 : m.Coprime p4 := (Nat.coprime_pow_right_iff (by omega) m p4).mp hcop4
    exact hp4.not_dvd_one (Nat.dvd_gcd dvd_rfl (dvd_trans ⟨t, mul_comm t p4⟩ hd1.1) |>.trans
      (by rw [hcop_p4.symm.gcd_eq_one]))
  have himg_sub : m.properDivisors.image (· * p4) ⊆ n.properDivisors := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨t, ht, rfl⟩ := hd
    rw [Nat.mem_properDivisors] at ht ⊢
    have hp4_dvd : p4 ∣ p4 ^ a4 := dvd_pow_self p4 (by omega)
    have hp4_le : p4 ≤ p4 ^ a4 := le_self_pow₀ hp4.one_lt.le (by omega)
    exact ⟨Nat.mul_dvd_mul ht.1 hp4_dvd,
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ht.2 hp4.pos) (Nat.mul_le_mul_left m hp4_le)⟩
  have hcomb (c : ℕ) (hc : Reach m.properDivisors c)
      (hrem : Reach m.properDivisors (E - c * p4)) (hle : c * p4 ≤ E) :
      Reach n.properDivisors E := by
    have hu' := reach_union_disj hdisj_p4 hrem (reach_scale hp4.pos hc)
    rw [show E - c * p4 + c * p4 = E by omega] at hu'
    exact reach_mono (Finset.union_subset hmpsub himg_sub) hu'
  have hreach_c_315 (c : ℕ) (hc : c = 1 ∨ (3 ≤ c ∧ c ≤ 306)) : Reach m.properDivisors c := by
    refine reach_mono (properDivisors_subset_mul (by omega) hu) ?_
    exact reach_315_proper (by omega)
  -- Case 0: E < L
  by_cases hE_lt : E < L
  · exact hsmall_E hE_lt
  -- Case 1: L ≤ E ≤ S - L
  by_cases hE_1 : E ≤ S - L
  · exact reach_mono hmpsub (hcov E (by omega) hE_1)
  -- Case 2: m + L ≤ E and E ≤ sigma 1 m - L
  by_cases hE_2 : m + L ≤ E ∧ E ≤ sigma 1 m - L
  · have hsub : Reach m.properDivisors (E - m) := hcov (E - m) (by omega) (by omega)
    have hins : Reach m.divisors E := by
      rw [divisors_eq_insert_proper hm_pos]
      simpa [show E - m + m = E by omega] using reach_insert (not_mem_properDivisors_self m) hsub
    exact reach_mono hmsub hins
  -- Case 3: E ∈ (S - L, m + L) OR (E > sigma 1 m - L, only possible when p4 < L = 3612!)
  · -- Subcase 3a: E > sigma 1 m - L (only happens if L = 3612 and p4 < 3612, so m ≥ 10^9!)
    by_cases htop : sigma 1 m - L < E
    · have hbigm : L = 3612 ∧ 1000000000 ≤ m := by
        rcases hLp4 with h | h
        · omega
        · exact h
      have hp4_lt : p4 < 3612 := by omega
      have hsig_ge_m := sigma_ge_self hm_pos
      set A := E - (S - L)
      set c := (A + p4 - 1) / p4
      have hc_lo : A ≤ c * p4 := by
        have : A + p4 - 1 < c * p4 + p4 := Nat.lt_div_mul_add (a := A + p4 - 1) hp4.pos
        omega
      have hc_hi : c * p4 ≤ A + p4 - 1 := Nat.div_mul_le_self (A + p4 - 1) p4
      have hc_geL : L ≤ c := by
        have hA_ge : m ≤ A := by omega
        have hLp4_lt : L * p4 < 3612 * 3612 := by
          rw [hbigm.1]
          exact Nat.mul_lt_mul_of_pos_left hp4_lt (by omega)
        exact Nat.le_of_mul_le_mul_right (by omega : L * p4 ≤ c * p4) hp4.pos
      have hc_le : c ≤ S - L := by
        have h2c : 2 * c ≤ c * p4 := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left c hp4.two_le
        omega
      exact hcomb c (hcov c hc_geL hc_le) (hcov (E - c * p4) (by omega) (by omega)) (by omega)
    -- Subcase 3b: S - L < E < m + L!
    · have hE_lo : S - L < E := by omega
      have hE_hi' : E < m + L := by omega
      set A := E - (S - L)
      have hA_pos : 1 ≤ A := by omega
      have hA_le : A < m - S + 2 * L := by omega
      by_cases hA_small : A ≤ 306 * p4
      · -- Choose c ∈ {1} ∪ [3, 306] with A ≤ c * p4 ≤ A + 2 * p4!
        let c0 := (A + p4 - 1) / p4
        let c := if c0 = 2 then 3 else c0
        have hc0_lo : A ≤ c0 * p4 := by
          have : A + p4 - 1 < c0 * p4 + p4 := Nat.lt_div_mul_add (a := A + p4 - 1) hp4.pos
          omega
        have hc0_hi : c0 * p4 ≤ A + p4 - 1 := Nat.div_mul_le_self (A + p4 - 1) p4
        have hc0_pos : 1 ≤ c0 := (Nat.le_div_iff_mul_le hp4.pos).mpr (by omega)
        have hc0_le : c0 ≤ 306 := by
          have : c0 < 307 := (Nat.div_lt_iff_lt_mul hp4.pos).mpr (by omega)
          omega
        have hc_ok : c = 1 ∨ (3 ≤ c ∧ c ≤ 306) := by dsimp [c]; split_ifs <;> omega
        have hc_lo : A ≤ c * p4 := by
          dsimp [c]; split_ifs with h
          · rw [h] at hc0_lo; omega
          · exact hc0_lo
        have hc_hi : c * p4 ≤ A + 2 * p4 := by
          dsimp [c]; split_ifs with h
          · rw [h] at hc0_hi; omega
          · omega
        exact hcomb c (hreach_c_315 c hc_ok) (hcov (E - c * p4) (by omega) (by omega)) (by omega)
      · -- A > 306 * p4 ⇒ p4 < A / 306 < (0.02 * m + 2*L) / 306 ⇒ (L + 1) * p4 << S - 2*L!
        have hp4_tiny : 306 * p4 < A := by omega
        let c := max L ((A + p4 - 1) / p4)
        have hc_geL : L ≤ c := le_max_left _ _
        have hc_lo : A ≤ c * p4 := by
          have h1 : (A + p4 - 1) / p4 ≤ c := le_max_right _ _
          have h2 : A ≤ ((A + p4 - 1) / p4) * p4 := by
            have : A + p4 - 1 < ((A + p4 - 1) / p4) * p4 + p4 :=
              Nat.lt_div_mul_add (a := A + p4 - 1) hp4.pos
            omega
          exact h2.trans (Nat.mul_le_mul_right p4 h1)
        have hc_hi : c * p4 ≤ max (L * p4) (A + p4) := by
          dsimp [c]
          rcases le_total L ((A + p4 - 1) / p4) with h | h
          · rw [max_eq_right h]
            have := Nat.div_mul_le_self (A + p4 - 1) p4
            exact le_trans (by omega) (le_max_right _ _)
          · rw [max_eq_left h]
            exact le_max_left _ _
        have hLp4_small : L * p4 ≤ S - 2 * L := by
          have h1 : L * (306 * p4) ≤ 3612 * A := Nat.mul_le_mul hL_small hp4_tiny.le
          have h2 : L * (306 * p4) = 306 * (L * p4) := by ring
          omega
        have hc_le : c ≤ S - L := by
          have hdiv : (A + p4 - 1) / p4 ≤ A + p4 - 1 := Nat.div_le_self _ _
          exact max_le (by omega) (by omega)
        have hcp4_le : c * p4 ≤ E - L :=
          hc_hi.trans (max_le (by omega) (by omega))
        exact hcomb c (hcov c hc_geL hc_le) (hcov (E - c * p4) (by omega) (by omega)) (by omega)

private lemma regime1_reach {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_ge : 107 ≤ p1) (hp1_le307 : p1 ≤ 307)
    (h12_2 : p1 + 2 ≤ p2) (h23_2 : p2 + 2 ≤ p3) (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hc1 : (315 : ℕ).Coprime p1) (hc2 : (315 : ℕ).Coprime p2)
    (hc3 : (315 : ℕ).Coprime p3) (hc4 : (315 : ℕ).Coprime p4)
    (hc12 : p1.Coprime p2) (hc13 : p1.Coprime p3) (hc14 : p1.Coprime p4)
    (hc23 : p2.Coprime p3) (hc24 : p2.Coprime p4) (hc34 : p3.Coprime p4)
    (hodd_fac : Odd (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hab_fac : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant)
    (hm2_def : (315 * (p1 ^ a1 * p2 ^ a2)).Deficient)
    (hm3_def : (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)).Deficient)
    (hcof4 : ∃ k > 0, sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
      2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) + k * p4 =
      sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))
    (hE_ge6 : 6 ≤ sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
      2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4))
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (h315_u3 : 315 * 107 * 109 * 113 ≤ 315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    Reach (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4).properDivisors
      (sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
        2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4)) := by
  set u3 := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hp1p : 0 < p1 ^ a1 := pow_pos hp1.pos a1
  have hp2p : 0 < p2 ^ a2 := pow_pos hp2.pos a2
  have hp3p : 0 < p3 ^ a3 := pow_pos hp3.pos a3
  have hu3_pos : 0 < u3 := Nat.mul_pos (Nat.mul_pos hp1p hp2p) hp3p
  have hcop315_u3 : (315 : ℕ).Coprime u3 :=
    ((hc1.pow_right a1).mul_right (hc2.pow_right a2)).mul_right (hc3.pow_right a3)
  have hcop_m3_p4 : (315 * u3).Coprime (p4 ^ a4) :=
    Nat.Coprime.mul_left (hc4.pow_right a4)
      ((((hc14.pow_left a1).mul_left (hc24.pow_left a2)).mul_left (hc34.pow_left a3)).pow_right a4)
  have hab_u3 : (315 * u3 * p4 ^ a4).Abundant := by
    have heq : 315 * u3 * p4 ^ a4 = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp [u3]; ring
    rwa [heq]
  have hp1_ne305 : p1 + 4 ≠ ∑ d ∈ (315 : ℕ).properDivisors, d := by
    rw [sum_properDivisors_315]
    intro h; have hp305 : p1 = 305 := by omega
    exact absurd (hp305 ▸ hp1) (by norm_num)
  have hcov_m1 : Covers (315 * p1 ^ a1).properDivisors 3 := by
    apply covers3_mul_prime_pow_mid (by omega) hp1 hc1.symm covers_315_proper
    · rw [sum_properDivisors_315]; omega
    · rw [sum_properDivisors_315]; omega
    · rw [sum_properDivisors_315]; omega
    · exact hp1_ne305
    · rw [sum_properDivisors_315]; omega
    · rw [sum_properDivisors_315]; omega
    · rw [sum_properDivisors_315]; omega
    · exact ⟨157, rfl⟩
    · exact ha1
  have hp2_le : p2 ≤ 16700 := p2_le_16700 hineq hp1_ge (by omega) h34
  have hp1_pow_ge : 107 ≤ p1 ^ a1 := hp1_ge.trans (le_self_pow₀ hp1.one_lt.le (by omega))
  have hSm1_tight : 309 * p1 ^ a1 + 624 ≤ ∑ d ∈ (315 * p1 ^ a1).properDivisors, d := by
    rw [sum_properDivisors_eq (Nat.mul_pos (by omega) hp1p),
      isMultiplicative_sigma.map_mul_of_coprime (hc1.pow_right a1), sigma_315]
    have hs1 : p1 ^ a1 + 1 ≤ sigma 1 (p1 ^ a1) := by
      have hge := sigma_prime_pow_ge_one hp1 ha1
      have hmul : (p1 + 1) * p1 ^ (a1 - 1) = p1 ^ a1 + p1 ^ (a1 - 1) := by
        rw [add_mul, one_mul, mul_comm p1, ← pow_succ, Nat.sub_add_cancel ha1]
      have h1le : 1 ≤ p1 ^ (a1 - 1) := Nat.one_le_pow _ _ hp1.pos
      omega
    omega
  have hcov_m2 : Covers (315 * p1 ^ a1 * p2 ^ a2).properDivisors 3 := by
    have hcop_m1_p2 : p2.Coprime (315 * p1 ^ a1) :=
      Nat.Coprime.mul_right hc2.symm (hc12.symm.pow_right a1)
    exact covers3_mul_prime_pow_small (by omega) hp2 hcop_m1_p2
      hcov_m1 (by omega) (by omega) a2 ha2
  have hcop_m2_p3 : p3.Coprime (315 * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hc3.symm (hc13.symm.pow_right a1))
      (hc23.symm.pow_right a2)
  have hSm2 : 309 * (p1 ^ a1 * p2 ^ a2) ≤ ∑ d ∈ (315 * p1 ^ a1 * p2 ^ a2).properDivisors, d := by
    simpa [mul_assoc] using sum_properDivisors_ge_of_315_mul
      (u := p1 ^ a1 * p2 ^ a2) (Nat.mul_pos hp1p hp2p) ((hc1.pow_right a1).mul_right (hc2.pow_right a2))
  have hm2_u_ge : 107 * 109 ≤ p1 ^ a1 * p2 ^ a2 := by
    have h2 : 109 ≤ p2 ^ a2 := (by omega : 109 ≤ p2).trans (le_self_pow₀ hp2.one_lt.le (by omega))
    exact Nat.mul_le_mul hp1_pow_ge h2
  have h3p3 : 3 * p3 < 2 * (315 * (p1 ^ a1 * p2 ^ a2)) := by
    apply three_mul_p3_lt_two_m2 (Nat.mul_pos hp1p hp2p)
      ((hc1.pow_right a1).mul_right (hc2.pow_right a2)) hp3 hp4 h34
    · simpa [mul_assoc] using hcop_m2_p3.symm.pow_right a3
    · simpa [u3, mul_assoc] using hcop_m3_p4
    · exact hm2_def
    · simpa [mul_assoc] using hab_fac
  have hcov_m3 : Covers (315 * u3).properDivisors 3 := by
    have hmul_eq : 315 * u3 = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp [u3]; ring
    rw [hmul_eq]
    have hm2_eq : 315 * p1 ^ a1 * p2 ^ a2 = 315 * (p1 ^ a1 * p2 ^ a2) := by ring
    by_cases h2p3 : 2 * p3 + 5 ≤ ∑ d ∈ (315 * p1 ^ a1 * p2 ^ a2).properDivisors, d
    · exact covers3_mul_prime_pow_small (by omega) hp3
        hcop_m2_p3 hcov_m2 h2p3 (by omega) a3 ha3
    · have hm2_def' : ∑ d ∈ (315 * p1 ^ a1 * p2 ^ a2).properDivisors, d <
          315 * p1 ^ a1 * p2 ^ a2 := by rw [hm2_eq]; exact hm2_def
      have hm2_odd : Odd (315 * p1 ^ a1 * p2 ^ a2) :=
        hodd_fac.of_dvd_nat ⟨p3 ^ a3 * p4 ^ a4, by ring⟩
      exact covers3_mul_prime_pow_mid (by omega) hp3 hcop_m2_p3 hcov_m2 hm2_def'
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hm2_odd a3 ha3
  exact reach_excess_of_covers_m3 hu3_pos hcop315_u3 hp4 hcop_m3_p4
    ha4 hm3_def hab_u3 le_rfl (by omega) (Or.inl (by omega)) hcof4 hcov_m3
    (fun hlt => by omega) h315_u3

private lemma regime2_reach {p1 p2 p3 p4 a1 a2 a3 a4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_311 : 311 ≤ p1) (hp1_le : p1 ≤ 401)
    (h12_2 : p1 + 2 ≤ p2) (h23_2 : p2 + 2 ≤ p3) (h34 : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hc1 : (315 : ℕ).Coprime p1) (hc2 : (315 : ℕ).Coprime p2)
    (hc3 : (315 : ℕ).Coprime p3) (hc4 : (315 : ℕ).Coprime p4)
    (hc12 : p1.Coprime p2) (hc13 : p1.Coprime p3) (hc14 : p1.Coprime p4)
    (hc23 : p2.Coprime p3) (hc24 : p2.Coprime p4) (hc34 : p3.Coprime p4)
    (hab_fac : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant)
    (hprim_fac : ∀ d ∈ (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient)
    (hm3_def : (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)).Deficient)
    (hcof4 : ∃ k > 0, sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
      2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) + k * p4 =
      sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)))
    (hE_mod : (sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
      2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4)) % 12 = 6)
    (hE_ge6 : 6 ≤ sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
      2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4))
    (hineq : 105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) < 104 * p1 * p2 * p3 * p4)
    (h315_u3 : 315 * 107 * 109 * 113 ≤ 315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    Reach (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4).properDivisors
      (sigma 1 (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4) -
        2 * (315 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4)) := by
  set u3 := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hp1p : 0 < p1 ^ a1 := pow_pos hp1.pos a1
  have hp2p : 0 < p2 ^ a2 := pow_pos hp2.pos a2
  have hp3p : 0 < p3 ^ a3 := pow_pos hp3.pos a3
  have hp4p : 0 < p4 ^ a4 := pow_pos hp4.pos a4
  have hu3_pos : 0 < u3 := Nat.mul_pos (Nat.mul_pos hp1p hp2p) hp3p
  have hcop315_u3 : (315 : ℕ).Coprime u3 :=
    ((hc1.pow_right a1).mul_right (hc2.pow_right a2)).mul_right (hc3.pow_right a3)
  have hcop_m3_p4 : (315 * u3).Coprime (p4 ^ a4) :=
    Nat.Coprime.mul_left (hc4.pow_right a4)
      ((((hc14.pow_left a1).mul_left (hc24.pow_left a2)).mul_left (hc34.pow_left a3)).pow_right a4)
  have hab_u3 : (315 * u3 * p4 ^ a4).Abundant := by
    have heq : 315 * u3 * p4 ^ a4 = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp [u3]; ring
    rwa [heq]
  have hp2_le : p2 ≤ 474 := p2_le_474 hineq hp1_311 (by omega) h34
  have hp3_le : p3 ≤ 640 := p3_le_640 hineq hp1_311 h12_2 h34
  -- Step 1: Covers (315 * p1 * p2).properDivisors 3612
  have hcov_12 : Covers (315 * p1 * p2).properDivisors 3612 :=
    covers_315_q1_q2 hp1 hp2 hp1_311 (by omega) h12_2 (by omega) (Or.inl ⟨hp1_le, hp2_le, rfl⟩)
  -- Step 2: Lift p3^a3 → Covers (315 * p1 * p2 * p3^a3).properDivisors 3612
  have hS12 : 309 * (p1 * p2) ≤ ∑ d ∈ (315 * p1 * p2).properDivisors, d := by
    simpa [mul_assoc] using sum_properDivisors_ge_of_315_mul
      (u := p1 * p2) (Nat.mul_pos hp1.pos hp2.pos) (hc1.mul_right hc2)
  have hcov_12_3 : Covers (315 * p1 * p2 * p3 ^ a3).properDivisors 3612 := by
    have hcop_12_3 : p3.Coprime (315 * p1 * p2) :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right hc3.symm hc13.symm) hc23.symm
    have hp12 : 311 * 313 ≤ p1 * p2 := Nat.mul_le_mul hp1_311 (by omega)
    have hp3_ge : 315 ≤ p3 := by omega
    have hmul3 : 315 * ∑ d ∈ (315 * p1 * p2).properDivisors, d ≤
        p3 * ∑ d ∈ (315 * p1 * p2).properDivisors, d := Nat.mul_le_mul_right _ hp3_ge
    have hassoc : 315 * p1 * p2 = 315 * (p1 * p2) := by ring
    exact coversL_mul_prime_pow (Nat.mul_pos (Nat.mul_pos (by omega) hp1.pos) hp2.pos)
      hp3 hcop_12_3 (by omega) hcov_12 (by omega) (by omega) a3 ha3
  -- Step 3: Lift p2^a2 using Q2 = 315 * p1 * p3^a3 and Q0_2 = 315 * p1 * p3 (LQ = 19000)
  have hcov_13 : Covers (315 * p1 * p3).properDivisors 19000 :=
    covers_315_q1_q2 hp1 hp3 hp1_311 (by omega) (by omega) hp3_le (Or.inr rfl)
  have hS13 : 309 * (p1 * p3) ≤ ∑ d ∈ (315 * p1 * p3).properDivisors, d := by
    simpa [mul_assoc] using sum_properDivisors_ge_of_315_mul
      (u := p1 * p3) (Nat.mul_pos hp1.pos hp3.pos) (hc1.mul_right hc3)
  have hcov_1_2a_3a : Covers (315 * p1 * p2 ^ a2 * p3 ^ a3).properDivisors 3612 := by
    set Q2 := 315 * p1 * p3 ^ a3
    have hQ2_dvd_n : Q2 ∣ 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      obtain ⟨k1, hk1⟩ := dvd_pow_self p1 (by omega : a1 ≠ 0)
      exact ⟨k1 * p2 ^ a2 * p4 ^ a4, by dsimp [Q2]; rw [hk1]; ring⟩
    have hQ2_lt_n : Q2 < 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have h1 : p1 ≤ p1 ^ a1 := le_self_pow₀ hp1.one_lt.le (by omega)
      have h2 : 1 < p2 ^ a2 * p4 ^ a4 :=
        lt_of_lt_of_le (one_lt_pow₀ hp2.one_lt (by omega)) (Nat.le_mul_of_pos_right _ hp4p)
      have hle : Q2 ≤ 315 * p1 ^ a1 * p3 ^ a3 := by dsimp [Q2]; gcongr
      calc Q2 < (315 * p1 ^ a1 * p3 ^ a3) * (p2 ^ a2 * p4 ^ a4) :=
            lt_of_le_of_lt hle (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by omega) hp1p) hp3p) h2)
        _ = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hQ2_def : Q2.Deficient := hprim_fac Q2 (Nat.mem_properDivisors.mpr ⟨hQ2_dvd_n, hQ2_lt_n⟩)
    have hsumQ2 : ∑ d ∈ Q2.divisors, d < 2 * Q2 := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      change (∑ d ∈ Q2.properDivisors, d) < Q2 at hQ2_def
      omega
    have hQ02_dvd : 315 * p1 * p3 ∣ Q2 := by
      obtain ⟨k3, hk3⟩ := dvd_pow_self p3 (by omega : a3 ≠ 0)
      exact ⟨k3, by dsimp [Q2]; rw [hk3]; ring⟩
    have hcop_p2_Q2 : p2.Coprime Q2 :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right hc2.symm hc12.symm) (hc23.pow_right a3)
    have hQ2p2_eq : Q2 * p2 = 315 * p1 * p2 * p3 ^ a3 := by dsimp [Q2]; ring
    have hSQ2p2 : 309 * (p1 * p2 * p3 ^ a3) ≤ ∑ d ∈ (Q2 * p2).properDivisors, d := by
      have : Q2 * p2 = 315 * (p1 * p2 * p3 ^ a3) := by dsimp [Q2]; ring
      rw [this]
      exact sum_properDivisors_ge_of_315_mul (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3p)
        ((hc1.mul_right hc2).mul_right (hc3.pow_right a3))
    have hQ2_eq_m : Q2 = 315 * (p1 * p3 ^ a3) := by dsimp [Q2]; ring
    have hp13 : 311 * 315 ≤ p1 * p3 := Nat.mul_le_mul hp1_311 (by omega)
    have hres := coversL_mul_prime_existing
      (Q0 := 315 * p1 * p3) (Q := Q2) (p := p2) (L := 3612) (LQ := 19000)
      (Nat.mul_pos (Nat.mul_pos (by omega) hp1.pos) hp3.pos)
      (Nat.mul_pos (Nat.mul_pos (by omega) hp1.pos) hp3p)
      hQ02_dvd hp2 hcop_p2_Q2 (by omega) (by omega)
      hcov_13 (by rwa [hQ2p2_eq])
      (by omega)
      (by
        have h1 : 311 * (309 * (311 * (p1 * p3 ^ a3))) ≤
            p2 * ∑ d ∈ (Q2 * p2).properDivisors, d := by
          have hp2_ge : 311 ≤ p2 := by omega
          calc 311 * (309 * (311 * (p1 * p3 ^ a3)))
              ≤ p2 * (309 * (p2 * (p1 * p3 ^ a3))) := by gcongr
            _ = p2 * (309 * (p1 * p2 * p3 ^ a3)) := by ring
            _ ≤ p2 * ∑ d ∈ (Q2 * p2).properDivisors, d := Nat.mul_le_mul_left p2 hSQ2p2
        have h3 : 1 ≤ p1 * p3 ^ a3 := Nat.mul_pos hp1.pos hp3p
        omega)
      a2 ha2
    have hfinal_eq : Q2 * p2 ^ a2 = 315 * p1 * p2 ^ a2 * p3 ^ a3 := by dsimp [Q2]; ring
    rwa [hfinal_eq] at hres
  -- Step 4: Lift p1^a1 using Q1 = 315 * p2^a2 * p3^a3 and Q0_1 = 315 * p2 * p3 (LQ = 19000)
  have hcov_23 : Covers (315 * p2 * p3).properDivisors 19000 :=
    covers_315_q1_q2 hp2 hp3 (by omega) hp2_le h23_2 hp3_le (Or.inr rfl)
  have hS23 : 309 * (p2 * p3) ≤ ∑ d ∈ (315 * p2 * p3).properDivisors, d := by
    simpa [mul_assoc] using sum_properDivisors_ge_of_315_mul
      (u := p2 * p3) (Nat.mul_pos hp2.pos hp3.pos) (hc2.mul_right hc3)
  have hcov_m3 : Covers (315 * u3).properDivisors 3612 := by
    set Q1 := 315 * p2 ^ a2 * p3 ^ a3
    have hQ1_dvd_n : Q1 ∣ 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
      ⟨p1 ^ a1 * p4 ^ a4, by dsimp [Q1]; ring⟩
    have hQ1_lt_n : Q1 < 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have h2 : 1 < p1 ^ a1 * p4 ^ a4 :=
        lt_of_lt_of_le (one_lt_pow₀ hp1.one_lt (by omega)) (Nat.le_mul_of_pos_right _ hp4p)
      calc Q1 < Q1 * (p1 ^ a1 * p4 ^ a4) :=
            lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by omega) hp2p) hp3p) h2
        _ = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by dsimp [Q1]; ring
    have hQ1_def : Q1.Deficient := hprim_fac Q1 (Nat.mem_properDivisors.mpr ⟨hQ1_dvd_n, hQ1_lt_n⟩)
    have hsumQ1 : ∑ d ∈ Q1.divisors, d < 2 * Q1 := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      change (∑ d ∈ Q1.properDivisors, d) < Q1 at hQ1_def
      omega
    have hQ01_dvd : 315 * p2 * p3 ∣ Q1 := by
      obtain ⟨k2, hk2⟩ := dvd_pow_self p2 (by omega : a2 ≠ 0)
      obtain ⟨k3, hk3⟩ := dvd_pow_self p3 (by omega : a3 ≠ 0)
      exact ⟨k2 * k3, by dsimp [Q1]; rw [hk2, hk3]; ring⟩
    have hcop_p1_Q1 : p1.Coprime Q1 :=
      Nat.Coprime.mul_right (Nat.Coprime.mul_right hc1.symm (hc12.pow_right a2)) (hc13.pow_right a3)
    have hQ1p1_eq : Q1 * p1 = 315 * p1 * p2 ^ a2 * p3 ^ a3 := by dsimp [Q1]; ring
    have hSQ1p1 : 309 * (p1 * p2 ^ a2 * p3 ^ a3) ≤ ∑ d ∈ (Q1 * p1).properDivisors, d := by
      have : Q1 * p1 = 315 * (p1 * p2 ^ a2 * p3 ^ a3) := by dsimp [Q1]; ring
      rw [this]
      exact sum_properDivisors_ge_of_315_mul (Nat.mul_pos (Nat.mul_pos hp1.pos hp2p) hp3p)
        ((hc1.mul_right (hc2.pow_right a2)).mul_right (hc3.pow_right a3))
    have hQ1_eq_m : Q1 = 315 * (p2 ^ a2 * p3 ^ a3) := by dsimp [Q1]; ring
    have hp23 : 313 * 315 ≤ p2 * p3 := Nat.mul_le_mul (by omega) (by omega)
    have hres := coversL_mul_prime_existing
      (Q0 := 315 * p2 * p3) (Q := Q1) (p := p1) (L := 3612) (LQ := 19000)
      (Nat.mul_pos (Nat.mul_pos (by omega) hp2.pos) hp3.pos)
      (Nat.mul_pos (Nat.mul_pos (by omega) hp2p) hp3p)
      hQ01_dvd hp1 hcop_p1_Q1 (by omega) (by omega)
      hcov_23 (by rwa [hQ1p1_eq])
      (by omega)
      (by
        have h1 : 311 * (309 * (311 * (p2 ^ a2 * p3 ^ a3))) ≤
            p1 * ∑ d ∈ (Q1 * p1).properDivisors, d := by
          calc 311 * (309 * (311 * (p2 ^ a2 * p3 ^ a3)))
              ≤ p1 * (309 * (p1 * (p2 ^ a2 * p3 ^ a3))) := by gcongr
            _ = p1 * (309 * (p1 * p2 ^ a2 * p3 ^ a3)) := by ring
            _ ≤ p1 * ∑ d ∈ (Q1 * p1).properDivisors, d := Nat.mul_le_mul_left p1 hSQ1p1
        have h3 : 1 ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_pos hp2p hp3p
        omega)
      a1 ha1
    have hfinal_eq : Q1 * p1 ^ a1 = 315 * u3 := by dsimp [Q1, u3]; ring
    rwa [hfinal_eq] at hres
  have hm3_big : 1000000000 ≤ 315 * u3 := by
    have h1 : 311 ≤ p1 ^ a1 := hp1_311.trans (le_self_pow₀ hp1.one_lt.le (by omega))
    have h2 : 313 ≤ p2 ^ a2 := (by omega : 313 ≤ p2).trans (le_self_pow₀ hp2.one_lt.le (by omega))
    have h3 : 315 ≤ p3 ^ a3 := (by omega : 315 ≤ p3).trans (le_self_pow₀ hp3.one_lt.le (by omega))
    have h123 : 311 * 313 * 315 ≤ u3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    calc 1000000000 ≤ 315 * (311 * 313 * 315) := by norm_num
      _ ≤ 315 * u3 := Nat.mul_le_mul_left 315 h123
  exact reach_excess_of_covers_m3 hu3_pos hcop315_u3 hp4 hcop_m3_p4
    ha4 hm3_def hab_u3 (by omega) le_rfl (Or.inr ⟨rfl, hm3_big⟩) hcof4 hcov_m3
    (fun hlt => by
      have heq_fac : 315 * u3 * p4 ^ a4 = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp [u3]; ring
      rw [heq_fac] at hlt hE_ge6 hE_mod ⊢
      exact reach_small_regime2 hp1 hp2 hp3 hp4 hp1_311 hp1_le
        h12_2 hp2_le h23_2 hp3_le h34 ha1 ha2 ha3 ha4 hab_fac rfl hE_ge6 hE_mod hlt)
    h315_u3

end OMA.P_Erdos470_315_H1

open Finset ArithmeticFunction OMA.P_Erdos470_315_H1
open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H1_R1.H1 := by
  intro n _hn hodd hab hprim hcard h315 hv3 hv5 hv7 hge107 hex401 hcof
  have hn_pos : 0 < n := hab.pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have h3dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 315) h315
  have h5dvd : 5 ∣ n := dvd_trans (by decide : 5 ∣ 315) h315
  have h7dvd : 7 ∣ n := dvd_trans (by decide : 7 ∣ 315) h315
  have hcore : ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn_ne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h5dvd, hn_ne⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h7dvd, hn_ne⟩
  have htail_card : (n.primeFactors \ {3, 5, 7}).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hcore, hcard]
    decide
  have hsort_len : (n.primeFactors \ {3, 5, 7}).sort.length = 4 := by
    rw [Finset.length_sort (· ≤ ·), htail_card]
  have hpw : (n.primeFactors \ {3, 5, 7}).sort.Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort (n.primeFactors \ {3, 5, 7}))
  match hL : (n.primeFactors \ {3, 5, 7}).sort with
  | [p1, p2, p3, p4] =>
    rw [hL] at hpw
    have hp_lt : p1 < p2 ∧ p2 < p3 ∧ p3 < p4 := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hpw
      exact ⟨hpw.1.1, hpw.2.1.1, hpw.2.2.1⟩
    rcases hp_lt with ⟨h12, h23, h34⟩
    have hmem_tail (q : ℕ) (hq : q ∈ [p1, p2, p3, p4]) : q ∈ n.primeFactors \ {3, 5, 7} :=
      (Finset.mem_sort (· ≤ ·)).mp (by rw [hL]; exact hq)
    have htail_eq : n.primeFactors \ {3, 5, 7} = {p1, p2, p3, p4} := by
      ext q
      rw [← Finset.mem_sort (· ≤ ·), hL]
      simp
    have hpf_eq : n.primeFactors = {3, 5, 7, p1, p2, p3, p4} := by
      have hu := Finset.union_sdiff_of_subset hcore
      rw [htail_eq] at hu
      rw [← hu]
      ext q
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hp1_mem : p1 ∈ n.primeFactors := (Finset.mem_sdiff.mp (hmem_tail p1 (by simp))).1
    have hp2_mem : p2 ∈ n.primeFactors := (Finset.mem_sdiff.mp (hmem_tail p2 (by simp))).1
    have hp3_mem : p3 ∈ n.primeFactors := (Finset.mem_sdiff.mp (hmem_tail p3 (by simp))).1
    have hp4_mem : p4 ∈ n.primeFactors := (Finset.mem_sdiff.mp (hmem_tail p4 (by simp))).1
    have hp1 : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
    have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors hp2_mem
    have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors hp3_mem
    have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors hp4_mem
    have hp1_ge : 107 ≤ p1 := by
      have h1 := hge107 p1 hp1_mem
      have hnot := (Finset.mem_sdiff.mp (hmem_tail p1 (by simp))).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      omega
    have hp1_le : p1 ≤ 401 := by
      obtain ⟨q, hq_mem, hq_lo, hq_hi⟩ := hex401
      have hq_tail : q ∈ n.primeFactors \ {3, 5, 7} := by
        rw [Finset.mem_sdiff]
        exact ⟨hq_mem, by simp; omega⟩
      rw [htail_eq] at hq_tail
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq_tail
      rcases hq_tail with rfl | rfl | rfl | rfl <;> omega
    set a1 := n.factorization p1
    set a2 := n.factorization p2
    set a3 := n.factorization p3
    set a4 := n.factorization p4
    have ha1 : 1 ≤ a1 := hp1.factorization_pos_of_dvd hn_ne (Nat.mem_primeFactors.mp hp1_mem).2.1
    have ha2 : 1 ≤ a2 := hp2.factorization_pos_of_dvd hn_ne (Nat.mem_primeFactors.mp hp2_mem).2.1
    have ha3 : 1 ≤ a3 := hp3.factorization_pos_of_dvd hn_ne (Nat.mem_primeFactors.mp hp3_mem).2.1
    have ha4 : 1 ≤ a4 := hp4.factorization_pos_of_dvd hn_ne (Nat.mem_primeFactors.mp hp4_mem).2.1
    have hn_fac : n = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have hprod := Nat.prod_primeFactors_pow_factorization hn_ne
      rw [hpf_eq] at hprod
      have hnd3 : (3 : ℕ) ∉ ({5, 7, p1, p2, p3, p4} : Finset ℕ) := by simp; omega
      have hnd5 : (5 : ℕ) ∉ ({7, p1, p2, p3, p4} : Finset ℕ) := by simp; omega
      have hnd7 : (7 : ℕ) ∉ ({p1, p2, p3, p4} : Finset ℕ) := by simp; omega
      have hnd1 : p1 ∉ ({p2, p3, p4} : Finset ℕ) := by simp; omega
      have hnd2 : p2 ∉ ({p3, p4} : Finset ℕ) := by simp; omega
      have hnd3' : p3 ∉ ({p4} : Finset ℕ) := by simp; omega
      rw [Finset.prod_insert hnd3, Finset.prod_insert hnd5, Finset.prod_insert hnd7,
        Finset.prod_insert hnd1, Finset.prod_insert hnd2, Finset.prod_insert hnd3',
        Finset.prod_singleton, hv3, hv5, hv7] at hprod
      calc n = 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))) := hprod
        _ = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hc1 : (315 : ℕ).Coprime p1 := OMA.P_Erdos470_315_H1.coprime_315_of_prime_ge hp1 hp1_ge
    have hc2 : (315 : ℕ).Coprime p2 := OMA.P_Erdos470_315_H1.coprime_315_of_prime_ge hp2 (by omega)
    have hc3 : (315 : ℕ).Coprime p3 := OMA.P_Erdos470_315_H1.coprime_315_of_prime_ge hp3 (by omega)
    have hc4 : (315 : ℕ).Coprime p4 := OMA.P_Erdos470_315_H1.coprime_315_of_prime_ge hp4 (by omega)
    have hcp (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) : q.Coprime r :=
      hq.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))
    have hc12 := hcp p1 p2 hp1 hp2 (by omega)
    have hc13 := hcp p1 p3 hp1 hp3 (by omega)
    have hc14 := hcp p1 p4 hp1 hp4 (by omega)
    have hc23 := hcp p2 p3 hp2 hp3 (by omega)
    have hc24 := hcp p2 p4 hp2 hp4 (by omega)
    have hc34 := hcp p3 p4 hp3 hp4 (by omega)
    set u3 := p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hp1p : 0 < p1 ^ a1 := pow_pos hp1.pos a1
    have hp2p : 0 < p2 ^ a2 := pow_pos hp2.pos a2
    have hp3p : 0 < p3 ^ a3 := pow_pos hp3.pos a3
    have hp4p : 0 < p4 ^ a4 := pow_pos hp4.pos a4
    have hu3_pos : 0 < u3 := Nat.mul_pos (Nat.mul_pos hp1p hp2p) hp3p
    have hcop315_u3 : (315 : ℕ).Coprime u3 :=
      ((hc1.pow_right a1).mul_right (hc2.pow_right a2)).mul_right (hc3.pow_right a3)
    have hn_eq : n = 315 * u3 * p4 ^ a4 := by rw [hn_fac]; dsimp [u3]; ring
    have hord4 : ordCompl[p4] n = 315 * u3 := by
      change n / p4 ^ a4 = 315 * u3
      rw [hn_eq]
      exact Nat.mul_div_cancel (315 * u3) hp4p
    have hm3_def : (315 * u3).Deficient := by
      apply hprim (315 * u3)
      rw [Nat.mem_properDivisors, hn_eq]
      exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (Nat.mul_pos (by omega) hu3_pos)
        (one_lt_pow₀ hp4.one_lt (by omega))⟩
    have hm2_def : (315 * (p1 ^ a1 * p2 ^ a2)).Deficient := by
      apply hprim (315 * (p1 ^ a1 * p2 ^ a2))
      rw [Nat.mem_properDivisors, hn_fac]
      refine ⟨⟨p3 ^ a3 * p4 ^ a4, by ring⟩, ?_⟩
      have hlt : 1 < p3 ^ a3 * p4 ^ a4 :=
        lt_of_lt_of_le (one_lt_pow₀ hp3.one_lt (by omega)) (Nat.le_mul_of_pos_right _ hp4p)
      calc 315 * (p1 ^ a1 * p2 ^ a2)
          < 315 * (p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4) :=
            lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (Nat.mul_pos hp1p hp2p)) hlt
        _ = 315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hcof4 : ∃ k > 0, sigma 1 (315 * u3 * p4 ^ a4) - 2 * (315 * u3 * p4 ^ a4) + k * p4 =
        sigma 1 (315 * u3) := by
      simpa [← hn_eq, hord4] using hcof p4 hp4_mem
    have hab_fac : (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Abundant := hn_fac ▸ hab
    have hodd_fac : Odd (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := hn_fac ▸ hodd
    have hprim_fac : ∀ d ∈ (315 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient :=
      hn_fac ▸ hprim
    have hineq := OMA.P_Erdos470_315_H1.four_prime_abundancy_ineq hp1 hp2 hp3 hp4 h12 h23 h34 hp1_ge hab_fac
    have hodd1 : p1 % 2 = 1 := by rcases hp1.eq_two_or_odd with h | h <;> omega
    have hodd2 : p2 % 2 = 1 := by rcases hp2.eq_two_or_odd with h | h <;> omega
    have hodd3 : p3 % 2 = 1 := by rcases hp3.eq_two_or_odd with h | h <;> omega
    have h12_2 : p1 + 2 ≤ p2 := by omega
    have h23_2 : p2 + 2 ≤ p3 := by omega
    have h315_u3 : 315 * 107 * 109 * 113 ≤ 315 * u3 := by
      have hp3_ne111 : p3 ≠ 111 := fun h => absurd (h ▸ hp3) (by norm_num)
      have h1 : 107 ≤ p1 ^ a1 := hp1_ge.trans (le_self_pow₀ hp1.one_lt.le (by omega))
      have h2 : 109 ≤ p2 ^ a2 := (by omega : 109 ≤ p2).trans (le_self_pow₀ hp2.one_lt.le (by omega))
      have h3 : 113 ≤ p3 ^ a3 := (by omega : 113 ≤ p3).trans (le_self_pow₀ hp3.one_lt.le (by omega))
      have h123 : 107 * 109 * 113 ≤ u3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hassoc : 315 * 107 * 109 * 113 = 315 * (107 * 109 * 113) := by ring
      rw [hassoc]
      exact Nat.mul_le_mul_left 315 h123
    have hexcess := OMA.P_Erdos470_315_H1.excess_mod_twelve (u := u3 * p4 ^ a4)
      (Nat.mul_pos hu3_pos hp4p) (by simpa [hn_eq, mul_assoc] using hodd)
      (hcop315_u3.mul_right (hc4.pow_right a4)) (by simpa [hn_eq, mul_assoc] using hab)
    have hE_mod : (sigma 1 (315 * u3 * p4 ^ a4) - 2 * (315 * u3 * p4 ^ a4)) % 12 = 6 := by
      simpa [mul_assoc] using hexcess.1
    have hE_ge6 : 6 ≤ sigma 1 (315 * u3 * p4 ^ a4) - 2 * (315 * u3 * p4 ^ a4) := by
      simpa [mul_assoc] using hexcess.2
    apply OMA.P_Erdos470_315_H1.pseudoperfect_of_reach_excess hn_pos hab
    rw [hn_eq]
    by_cases hreg : p1 ≤ 307
    · exact OMA.P_Erdos470_315_H1.regime1_reach hp1 hp2 hp3 hp4 hp1_ge hreg h12_2 h23_2 h34
        ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc12 hc13 hc14 hc23 hc24 hc34
        hodd_fac hab_fac hm2_def hm3_def hcof4 hE_ge6 hineq h315_u3
    · have hp1_311 : 311 ≤ p1 := by
        have hgt : 307 < p1 := by omega
        have hne : p1 ≠ 308 ∧ p1 ≠ 309 ∧ p1 ≠ 310 :=
          ⟨fun h => absurd (h ▸ hp1) (by norm_num),
           fun h => absurd (h ▸ hp1) (by norm_num),
           fun h => absurd (h ▸ hp1) (by norm_num)⟩
        omega
      exact OMA.P_Erdos470_315_H1.regime2_reach hp1 hp2 hp3 hp4 hp1_311 hp1_le h12_2 h23_2 h34
        ha1 ha2 ha3 ha4 hc1 hc2 hc3 hc4 hc12 hc13 hc14 hc23 hc24 hc34
        hab_fac hprim_fac hm3_def hcof4 hE_mod hE_ge6 hineq h315_u3
  | [] => rw [hL] at hsort_len; simp at hsort_len
  | [_] => rw [hL] at hsort_len; simp at hsort_len
  | [_, _] => rw [hL] at hsort_len; simp at hsort_len
  | [_, _, _] => rw [hL] at hsort_len; simp at hsort_len
  | _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hsort_len; simp at hsort_len

