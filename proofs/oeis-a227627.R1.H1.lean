import OMAReductions.R_oeis_a227627_R1

-- Step oeis-a227627.R1.H1: hypothesis H1 of reduction oeis-a227627.R1
-- Credit: @EtienneLefranc
-- H1 := ∀ k : ℕ, 1 < k →   ((k.Prime ∨ ∃ a : ℕ, k = 5^a) ↔     ∀ d : ℕ, d ∣ fib (5*k) / (5*fib k) ↔       d ∣ fib (5*k) ∧ ∀ i : ℕ, 0 < i → i < 5*k → d.Coprime (fib i))

namespace OMA_a227627_H1

open Nat

private lemma cassini_sq (m : ℕ) :
    ((fib (m + 1) : ℤ) ^ 2 - (fib m : ℤ) * (fib (m + 1) : ℤ) - (fib m : ℤ) ^ 2) ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fib_add_two]
    push_cast
    rw [← ih]
    ring

private lemma fib_five_mul_succ (m : ℕ) :
    fib (5 * (m + 1)) = 5 * fib (m + 1) * (5 * fib (m + 1) ^ 2 * fib m * fib (m + 2) + 1) := by
  have h21 : fib (2 * m + 1) = fib m * fib m + fib (m + 1) * fib (m + 1) := by
    have h := fib_add m m
    rwa [show m + m + 1 = 2 * m + 1 by omega] at h
  have h22 : fib (2 * m + 2) = fib m * fib (m + 1) + fib (m + 1) * fib (m + 2) := by
    have h := fib_add m (m + 1)
    rwa [show m + (m + 1) + 1 = 2 * m + 2 by omega] at h
  have h23 : fib (2 * m + 3) = fib (2 * m + 1) + fib (2 * m + 2) := fib_add_two
  have h32 : fib (3 * m + 2) = fib (2 * m + 1) * fib m + fib (2 * m + 2) * fib (m + 1) := by
    have h := fib_add (2 * m + 1) m
    rwa [show 2 * m + 1 + m + 1 = 3 * m + 2 by omega] at h
  have h33 : fib (3 * m + 3) = fib (2 * m + 1) * fib (m + 1) + fib (2 * m + 2) * fib (m + 2) := by
    have h := fib_add (2 * m + 1) (m + 1)
    rwa [show 2 * m + 1 + (m + 1) + 1 = 3 * m + 3 by omega] at h
  have h55 : fib (5 * (m + 1)) =
      fib (3 * m + 2) * fib (2 * m + 2) + fib (3 * m + 3) * fib (2 * m + 3) := by
    have h := fib_add (3 * m + 2) (2 * m + 2)
    rwa [show 3 * m + 2 + (2 * m + 2) + 1 = 5 * (m + 1) by omega] at h
  have h2 : fib (m + 2) = fib m + fib (m + 1) := fib_add_two
  have hc := cassini_sq m
  zify at h21 h22 h23 h32 h33 h55 h2 ⊢
  rw [h55, h32, h33, h23, h22, h21, h2]
  linear_combination 5 * (fib (m + 1) : ℤ) * hc

private lemma quot_eq (m : ℕ) :
    fib (5 * (m + 1)) / (5 * fib (m + 1)) =
      5 * fib (m + 1) ^ 2 * fib m * fib (m + 2) + 1 := by
  rw [fib_five_mul_succ]
  have hpos : 0 < 5 * fib (m + 1) := Nat.mul_pos (by decide) (fib_pos.mpr (Nat.succ_pos m))
  exact Nat.mul_div_cancel_left _ hpos

private lemma quot_mul_eq {k : ℕ} (hk : 0 < k) :
    5 * fib k * (fib (5 * k) / (5 * fib k)) = fib (5 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [quot_eq, fib_five_mul_succ]

private lemma quot_coprime_five_mul_fib {k : ℕ} (hk : 0 < k) :
    (fib (5 * k) / (5 * fib k)).Coprime (5 * fib k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [quot_eq]
  have heq : 5 * fib (m + 1) ^ 2 * fib m * fib (m + 2) + 1 =
      (5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) + 1 := by ring
  rw [heq, Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd ((5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) + 1)
      (5 * fib (m + 1)) ∣ 1 := by
    have hd1 : Nat.gcd ((5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) + 1)
        (5 * fib (m + 1)) ∣ (5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) + 1 :=
      Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd ((5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) + 1)
        (5 * fib (m + 1)) ∣ (5 * fib (m + 1)) * (fib (m + 1) * fib m * fib (m + 2)) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    exact (Nat.dvd_add_right hd2).mp hd1
  exact Nat.dvd_one.mp h1

private lemma quot_gt_one {k : ℕ} (hk : 1 < k) :
    1 < fib (5 * k) / (5 * fib k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [quot_eq]
  have hm : 0 < m := by omega
  have h1 : 1 ≤ fib m := fib_pos.mpr hm
  have h2 : 1 ≤ fib (m + 1) := fib_pos.mpr (by omega)
  have h3 : 1 ≤ fib (m + 2) := fib_pos.mpr (by omega)
  have hprod : 1 ≤ fib (m + 1) ^ 2 * fib m * fib (m + 2) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
  have h5 : 5 * fib (m + 1) ^ 2 * fib m * fib (m + 2) =
      5 * (fib (m + 1) ^ 2 * fib m * fib (m + 2)) := by ring
  omega

private lemma fib_dvd_of_dvd {a b : ℕ} (h : a ∣ b) : fib a ∣ fib b := by
  have hg : fib (a.gcd b) = (fib a).gcd (fib b) := fib_gcd a b
  rw [Nat.gcd_eq_left h] at hg
  rw [hg]
  exact Nat.gcd_dvd_right _ _

private lemma fib_dvd_five_mul_fib_of_proper_dvd {k g : ℕ} (hk : 1 < k)
    (hkp : k.Prime ∨ ∃ a : ℕ, k = 5 ^ a) (hg : g ∣ 5 * k) (hglt : g < 5 * k) :
    fib g ∣ 5 * fib k := by
  have h5p : Nat.Prime 5 := by decide
  have hchoice : g ∣ k ∨ g = 5 := by
    rcases hkp with hp | ⟨a, rfl⟩
    · by_cases hkg : k ∣ g
      · rcases hkg with ⟨t, rfl⟩
        have ht5 : t ∣ 5 := by
          rcases hg with ⟨u, hu⟩
          refine ⟨u, ?_⟩
          have hk0 : 0 < k := by omega
          nlinarith
        rcases (Nat.dvd_prime h5p).mp ht5 with rfl | rfl
        · exact Or.inl (by simp)
        · omega
      · have hcop : k.Coprime g := hp.coprime_iff_not_dvd.mpr hkg
        have hg5 : g ∣ 5 := hcop.symm.dvd_of_dvd_mul_right hg
        rcases (Nat.dvd_prime h5p).mp hg5 with rfl | rfl
        · exact Or.inl (one_dvd k)
        · exact Or.inr rfl
    · have hpow : g ∣ 5 ^ (a + 1) := by
        simpa [pow_succ, mul_comm] using hg
      rcases (Nat.dvd_prime_pow h5p).mp hpow with ⟨j, hja, rfl⟩
      have hjlt : j < a + 1 := by
        by_contra hge
        have hjeq : j = a + 1 := by omega
        subst hjeq
        have : 5 ^ (a + 1) = 5 * 5 ^ a := by rw [pow_succ, mul_comm]
        omega
      exact Or.inl (Nat.pow_dvd_pow 5 (by omega : j ≤ a))
  rcases hchoice with hgk | rfl
  · exact dvd_mul_of_dvd_right (fib_dvd_of_dvd hgk) 5
  · exact dvd_mul_right 5 (fib k)

private lemma exists_good_proper_divisor {k : ℕ} (hk : 1 < k)
    (hnot : ¬ (k.Prime ∨ ∃ a : ℕ, k = 5 ^ a)) :
    ∃ r : ℕ, 1 < r ∧ r < k ∧ r ∣ k ∧ (5 * r).gcd k = r := by
  have h5p : Nat.Prime 5 := by decide
  have hk0 : k ≠ 0 := by omega
  let a := k.factorization 5
  by_cases ha : 0 < a
  · refine ⟨5 ^ a, ?_, ?_, Nat.ordProj_dvd k 5, ?_⟩
    · have : 5 ^ 1 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
      omega
    · have hdvd : 5 ^ a ∣ k := Nat.ordProj_dvd k 5
      have hle : 5 ^ a ≤ k := Nat.le_of_dvd (by omega) hdvd
      have hne : 5 ^ a ≠ k := fun h => hnot (Or.inr ⟨a, h.symm⟩)
      omega
    · set u := k / 5 ^ a
      have hku : 5 ^ a * u = k := Nat.mul_div_cancel' (Nat.ordProj_dvd k 5)
      have h5u : ¬ 5 ∣ u := Nat.not_dvd_ordCompl h5p hk0
      have hcop : Nat.Coprime 5 u := h5p.coprime_iff_not_dvd.mpr h5u
      rw [← hku, show 5 * 5 ^ a = 5 ^ a * 5 by ring, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  · have ha0 : k.factorization 5 = 0 := by omega
    have h5nk : ¬ 5 ∣ k := by
      intro h5k
      have hle := (h5p.dvd_iff_one_le_factorization hk0).mp h5k
      omega
    have hcop5k : Nat.Coprime 5 k := h5p.coprime_iff_not_dvd.mpr h5nk
    let r := k.minFac
    have hrp : r.Prime := Nat.minFac_prime (by omega)
    have hrk : r ∣ k := Nat.minFac_dvd k
    have hne : r ≠ k := fun h => hnot (Or.inl (h ▸ hrp))
    have hle : r ≤ k := Nat.le_of_dvd (by omega) hrk
    refine ⟨r, hrp.one_lt, by omega, hrk, ?_⟩
    rw [Nat.Coprime.gcd_mul_left_cancel r hcop5k, Nat.gcd_eq_left hrk]

end OMA_a227627_H1

theorem OMA.solution : OMA.R_oeis_a227627_R1.H1 := by
  intro k hk
  open OMA_a227627_H1 in
  constructor
  · intro hkp d
    have hqmul := quot_mul_eq (k := k) (by omega)
    have hqcop := quot_coprime_five_mul_fib (k := k) (by omega)
    constructor
    · intro hd
      have hQ_dvd : Nat.fib (5 * k) / (5 * Nat.fib k) ∣ Nat.fib (5 * k) :=
        ⟨5 * Nat.fib k, hqmul.symm.trans (mul_comm _ _)⟩
      have hd5k : d ∣ Nat.fib (5 * k) := dvd_trans hd hQ_dvd
      refine ⟨hd5k, fun i hi0 hilt => ?_⟩
      let g := (5 * k).gcd i
      have hg_dvd : g ∣ 5 * k := Nat.gcd_dvd_left _ _
      have hg_lt : g < 5 * k := lt_of_le_of_lt (Nat.gcd_le_right _ hi0) hilt
      have hfg : Nat.fib g ∣ 5 * Nat.fib k :=
        fib_dvd_five_mul_fib_of_proper_dvd hk hkp hg_dvd hg_lt
      have hdcop5k : d.Coprime (5 * Nat.fib k) := hqcop.coprime_dvd_left hd
      have hdcopg : d.Coprime (Nat.fib g) := hdcop5k.coprime_dvd_right hfg
      rw [Nat.coprime_iff_gcd_eq_one]
      have ht : d.gcd (Nat.fib i) ∣ Nat.fib g := by
        have h1 : d.gcd (Nat.fib i) ∣ Nat.fib (5 * k) := dvd_trans (Nat.gcd_dvd_left _ _) hd5k
        have h2 : d.gcd (Nat.fib i) ∣ Nat.fib i := Nat.gcd_dvd_right _ _
        have h3 : d.gcd (Nat.fib i) ∣ (Nat.fib (5 * k)).gcd (Nat.fib i) := Nat.dvd_gcd h1 h2
        rwa [← Nat.fib_gcd] at h3
      have h1 : d.gcd (Nat.fib i) ∣ d.gcd (Nat.fib g) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ht
      rw [hdcopg.gcd_eq_one] at h1
      exact Nat.dvd_one.mp h1
    · rintro ⟨hd5k, hcop⟩
      have hc5 : d.Coprime 5 := by
        have h5 : Nat.fib 5 = 5 := by decide
        have := hcop 5 (by omega) (by omega)
        rwa [h5] at this
      have hcfk : d.Coprime (Nat.fib k) := hcop k (by omega) (by omega)
      have hc5fk : d.Coprime (5 * Nat.fib k) := hc5.mul_right hcfk
      rw [← hqmul] at hd5k
      exact hc5fk.dvd_of_dvd_mul_left hd5k
  · intro hiff
    by_contra hnot
    obtain ⟨r, hr1, hrlt, hrk, hgcd⟩ := exists_good_proper_divisor hk hnot
    let d := Nat.fib (5 * r) / (5 * Nat.fib r)
    have hd_gt : 1 < d := quot_gt_one hr1
    have hd_mul_r := quot_mul_eq (k := r) (by omega)
    have hd_dvd_5r : d ∣ Nat.fib (5 * r) :=
      ⟨5 * Nat.fib r, hd_mul_r.symm.trans (mul_comm _ _)⟩
    have hd_dvd_5k : d ∣ Nat.fib (5 * k) :=
      dvd_trans hd_dvd_5r (fib_dvd_of_dvd (Nat.mul_dvd_mul_left 5 hrk))
    have hdcop_r : d.Coprime (5 * Nat.fib r) := quot_coprime_five_mul_fib (k := r) (by omega)
    have hdcop5 : d.Coprime 5 := hdcop_r.coprime_dvd_right (dvd_mul_right 5 _)
    have hdcopfr : d.Coprime (Nat.fib r) := hdcop_r.coprime_dvd_right (dvd_mul_left _ 5)
    have hdcopfk : d.Coprime (Nat.fib k) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have ht : d.gcd (Nat.fib k) ∣ Nat.fib r := by
        have h1 : d.gcd (Nat.fib k) ∣ Nat.fib (5 * r) := dvd_trans (Nat.gcd_dvd_left _ _) hd_dvd_5r
        have h2 : d.gcd (Nat.fib k) ∣ Nat.fib k := Nat.gcd_dvd_right _ _
        have h3 : d.gcd (Nat.fib k) ∣ (Nat.fib (5 * r)).gcd (Nat.fib k) := Nat.dvd_gcd h1 h2
        rwa [← Nat.fib_gcd, hgcd] at h3
      have h1 : d.gcd (Nat.fib k) ∣ d.gcd (Nat.fib r) :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ht
      rw [hdcopfr.gcd_eq_one] at h1
      exact Nat.dvd_one.mp h1
    have hdcop5fk : d.Coprime (5 * Nat.fib k) := hdcop5.mul_right hdcopfk
    have hd_dvd_Qk : d ∣ Nat.fib (5 * k) / (5 * Nat.fib k) := by
      have hqmul_k := quot_mul_eq (k := k) (by omega)
      rw [← hqmul_k] at hd_dvd_5k
      exact hdcop5fk.dvd_of_dvd_mul_left hd_dvd_5k
    have hcop_5r : d.Coprime (Nat.fib (5 * r)) :=
      ((hiff d).mp hd_dvd_Qk).2 (5 * r) (by omega) (by omega)
    have hd_one : d ∣ 1 := by
      have := Nat.dvd_gcd dvd_rfl hd_dvd_5r
      rwa [hcop_5r.gcd_eq_one] at this
    have := Nat.dvd_one.mp hd_one
    omega
