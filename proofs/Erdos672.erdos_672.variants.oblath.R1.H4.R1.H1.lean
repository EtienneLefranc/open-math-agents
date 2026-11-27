import OMAReductions.R_Erdos672_erdos_672_variants_oblath_R1_H4_R1
import Mathlib

/-!
# Step H1 of Erdős 672 (Obláth): Only Trivial Integer Solutions to `x ^ 5 + y ^ 5 = 2 * z ^ 5`

We prove `OMA.R_Erdos672_erdos_672_variants_oblath_R1_H4_R1.H1`, namely that for integers `x`, `y`,
`z`, if `x ^ 5 + y ^ 5 = 2 * z ^ 5` then `x = y ∨ z = 0` (Dénes 1952).

After removing common prime factors of `x` and `y`:
* When `5 ∣ z`, Dirichlet's fifth-power descent in `QuadraticAlgebra ℤ 1 1` (`ℤ[(1 + √5)/2]`)
  eliminates `x ^ 5 + y ^ 5 = 2 ^ m * 5 ^ n * Z ^ 5` for `m ≥ 1, n ≥ 3`.
* When `5 ∤ z`, we generalize the equation to `ℤ[(1 + √5)/2]` and perform infinite descent on
  `|norm z|` via factorization in the PID `𝓞 (CyclotomicField 5 ℚ)` and the unit structure
  `(𝓞 (CyclotomicField 5 ℚ))ˣ = ⟨ζ⟩ × ℤ[(1 + √5)/2]ˣ`.
-/

open NumberField QuadraticAlgebra

namespace OMA672H1

/- ## Section 1: Euclidean Structure and Units of `ℤ[(1 + √5)/2]` -/

abbrev R := QuadraticAlgebra ℤ 1 1

lemma five_dvd_of_sq_dvd {x : ℤ} (h : (5 : ℤ) ∣ x ^ 2) : (5 : ℤ) ∣ x :=
  Int.Prime.dvd_pow' Nat.prime_five h

lemma not_isUnit_five : ¬ IsUnit (5 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

lemma isCoprime_five_of_not_dvd {n : ℤ} (h : ¬ (5 : ℤ) ∣ n) : IsCoprime n 5 := by
  have hdiv : 5 * (n / 5) + n % 5 = n := Int.mul_ediv_add_emod n 5
  have hr0 : 0 ≤ n % 5 := Int.emod_nonneg n (by omega)
  have hr5 : n % 5 < 5 := Int.emod_lt_of_pos n (by omega)
  have hr_ne : n % 5 ≠ 0 := fun h0 => h (Int.dvd_of_emod_eq_zero h0)
  set q := n / 5
  set r := n % 5
  interval_cases r
  · exact absurd rfl hr_ne
  · exact ⟨1, -q, by omega⟩
  · exact ⟨3, -3 * q - 1, by omega⟩
  · exact ⟨2, -2 * q - 1, by omega⟩
  · exact ⟨-1, q + 1, by omega⟩

lemma even_iff_zmod2 (n : ℤ) : Even n ↔ (n : ZMod 2) = 0 := by
  have h2 : Even n ↔ ((2 : ℕ) : ℤ) ∣ n :=
    ⟨fun ⟨k, hk⟩ => ⟨k, by omega⟩, fun ⟨k, hk⟩ => ⟨k, by omega⟩⟩
  rw [h2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma odd_iff_zmod2 (n : ℤ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [← Int.not_even_iff_odd, even_iff_zmod2]
  generalize (n : ZMod 2) = x
  revert x; decide

lemma norm_eq_zero_aux : ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n →
    (2 * x + y) ^ 2 = 5 * y ^ 2 → x = 0 ∧ y = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn h
    have h5a : (5 : ℤ) ∣ (2 * x + y) := five_dvd_of_sq_dvd (h ▸ dvd_mul_right 5 _)
    obtain ⟨k, hk⟩ := h5a
    have hy2 : y ^ 2 = 5 * k ^ 2 := by
      have h25 : 25 * k ^ 2 = 5 * y ^ 2 := by
        calc 25 * k ^ 2 = (5 * k) ^ 2 := by ring
          _ = 5 * y ^ 2 := by rw [← hk, h]
      linarith
    have h5y : (5 : ℤ) ∣ y := five_dvd_of_sq_dvd (hy2 ▸ dvd_mul_right 5 _)
    obtain ⟨y1, rfl⟩ := h5y
    have h5x : (5 : ℤ) ∣ x := by
      have h2x : (5 : ℤ) ∣ 2 * x := ⟨k - y1, by omega⟩
      rcases Int.Prime.dvd_mul' Nat.prime_five h2x with h2 | hx
      · norm_num at h2
      · exact hx
    obtain ⟨x1, rfl⟩ := h5x
    by_cases hy0 : y1 = 0
    · subst hy0
      simp at h
      exact ⟨by omega, rfl⟩
    · have h1 : (2 * x1 + y1) ^ 2 = 5 * y1 ^ 2 := by
        have : 25 * (2 * x1 + y1) ^ 2 = 25 * (5 * y1 ^ 2) := by linear_combination h
        linarith
      have hlt : y1.natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have hypos : 0 < y1.natAbs := Int.natAbs_pos.mpr hy0
        have h5 : (5 : ℤ).natAbs = 5 := rfl
        rw [h5]
        omega
      obtain ⟨hx1, hy1⟩ := ih _ hlt x1 y1 rfl h1
      exact ⟨by simp [hx1], by simp [hy1]⟩

lemma R_norm_eq_zero {z : R} (hz : z.norm = 0) : z = 0 := by
  have h4 : (2 * z.re + z.im) ^ 2 = 5 * z.im ^ 2 := by
    have : z.re * z.re + 1 * z.re * z.im - 1 * z.im * z.im = 0 := hz
    linear_combination 4 * this
  obtain ⟨hre, him⟩ := norm_eq_zero_aux _ z.re z.im rfl h4
  ext <;> simp [hre, him]

instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have hn : a.norm * b.norm = 0 := by
      rw [← map_mul, hab, QuadraticAlgebra.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl (R_norm_eq_zero ha)
    · exact Or.inr (R_norm_eq_zero hb)

instance : IsDomain R := NoZeroDivisors.to_isDomain R

def nearestDiv (N d : ℤ) : ℤ :=
  let Ns := if 0 ≤ d then N else -N
  (2 * Ns + |d|) / (2 * |d|)

lemma nearestDiv_spec (N : ℤ) {d : ℤ} (hd : d ≠ 0) :
    4 * (N - nearestDiv N d * d) ^ 2 ≤ d ^ 2 := by
  dsimp [nearestDiv]
  set Ns := if 0 ≤ d then N else -N
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have h2d : 0 < 2 * |d| := by omega
  set q := (2 * Ns + |d|) / (2 * |d|)
  set r := (2 * Ns + |d|) % (2 * |d|)
  have hdiv : 2 * |d| * q + r = 2 * Ns + |d| := Int.mul_ediv_add_emod (2 * Ns + |d|) (2 * |d|)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * |d| := Int.emod_lt_of_pos _ h2d
  have hdiff : (N - q * d) ^ 2 = (Ns - q * |d|) ^ 2 := by
    by_cases h : 0 ≤ d
    · simp [Ns, h, abs_of_nonneg h]
    · have h' : d < 0 := lt_of_not_ge h
      simp [Ns, h, abs_of_neg h']
      ring
  rw [hdiff]
  have heq : 2 * (Ns - q * |d|) = r - |d| := by linear_combination -hdiv
  have hlin1 : -|d| ≤ 2 * (Ns - q * |d|) := by omega
  have hlin2 : 2 * (Ns - q * |d|) ≤ |d| := by omega
  have hsq : (2 * (Ns - q * |d|)) ^ 2 ≤ |d| ^ 2 := by nlinarith
  have habs : |d| ^ 2 = d ^ 2 := sq_abs d
  nlinarith

def R_div (a b : R) : R :=
  if b = 0 then 0 else
    let d := b.norm
    let num := a * star b
    ⟨nearestDiv num.re d, nearestDiv num.im d⟩

instance : EuclideanDomain R where
  quotient := R_div
  quotient_zero a := by simp [R_div]
  remainder a b := a - R_div a b * b
  quotient_mul_add_remainder_eq a b := by ring
  r a b := a.norm.natAbs < b.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : R => z.norm.natAbs) wellFounded_lt
  remainder_lt a {b} hb := by
    have hd : b.norm ≠ 0 := fun h => hb (R_norm_eq_zero h)
    have hq : R_div a b = ⟨nearestDiv (a * star b).re b.norm, nearestDiv (a * star b).im b.norm⟩ := by
      simp [R_div, hb]
    set q := R_div a b
    set rem := a - q * b
    set d := b.norm
    set X := (a * star b).re - q.re * d
    set Y := (a * star b).im - q.im * d
    have hX : 4 * X ^ 2 ≤ d ^ 2 := by
      dsimp only [X]
      rw [hq]
      exact nearestDiv_spec _ hd
    have hY : 4 * Y ^ 2 ≤ d ^ 2 := by
      dsimp only [Y]
      rw [hq]
      exact nearestDiv_spec _ hd
    have hrem_mul : rem * star b = ⟨X, Y⟩ := by
      have hbb : b * star b = algebraMap ℤ R d := (algebraMap_norm_eq_mul_star b).symm
      calc rem * star b = a * star b - q * (b * star b) := by ring
        _ = a * star b - q * algebraMap ℤ R d := by rw [hbb]
        _ = ⟨X, Y⟩ := by ext <;> simp [X, Y]
    have hnorm_prod : rem.norm * d = X * X + 1 * X * Y - 1 * Y * Y := by
      have := congr_arg QuadraticAlgebra.norm hrem_mul
      rw [map_mul, QuadraticAlgebra.norm_star] at this
      exact this
    have hd2_pos : 1 ≤ d ^ 2 := by
      have : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      omega
    have hup : rem.norm * d < d ^ 2 := by
      have : 16 * (rem.norm * d) = 20 * X ^ 2 - 4 * (X - 2 * Y) ^ 2 := by
        rw [hnorm_prod]; ring
      nlinarith [sq_nonneg (X - 2 * Y)]
    have hlo : -(d ^ 2) < rem.norm * d := by
      have : 16 * (rem.norm * d) = 4 * (2 * X + Y) ^ 2 - 20 * Y ^ 2 := by
        rw [hnorm_prod]; ring
      nlinarith [sq_nonneg (2 * X + Y)]
    have habs_lt : (rem.norm * d).natAbs < (d ^ 2).natAbs := by
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs,
        abs_of_pos (show 0 < d ^ 2 by omega), abs_lt]
      exact ⟨hlo, hup⟩
    rw [Int.natAbs_mul, sq, Int.natAbs_mul] at habs_lt
    exact Nat.lt_of_mul_lt_mul_right habs_lt
  mul_left_not_lt a {b} hb := by
    rw [map_mul, Int.natAbs_mul]
    have hbn : b.norm ≠ 0 := fun h => hb (R_norm_eq_zero h)
    have hb1 : 1 ≤ b.norm.natAbs := Int.natAbs_pos.mpr hbn
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ hb1)

def ω₀ : R := ⟨0, 1⟩
def ω_inv : R := ⟨-1, 1⟩

lemma ω₀_mul_inv : ω₀ * ω_inv = 1 := by
  ext <;> simp [ω₀, ω_inv]

lemma isUnit_ω₀ : IsUnit ω₀ :=
  ⟨⟨ω₀, ω_inv, ω₀_mul_inv, by rw [mul_comm]; exact ω₀_mul_inv⟩, rfl⟩

lemma isUnit_ω_inv : IsUnit ω_inv :=
  ⟨⟨ω_inv, ω₀, by rw [mul_comm]; exact ω₀_mul_inv, ω₀_mul_inv⟩, rfl⟩

lemma unit_form_neg {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ -v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  exact ⟨r, hr, -η, hη.neg, by ring⟩

lemma unit_form_mul_ω₀ {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ ω₀ * v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  rw [Finset.mem_range] at hr
  interval_cases r
  · exact ⟨1, by simp, η, hη, by ring⟩
  · exact ⟨2, by simp, η, hη, by ring⟩
  · exact ⟨3, by simp, η, hη, by ring⟩
  · exact ⟨4, by simp, η, hη, by ring⟩
  · exact ⟨0, by simp, ω₀ * η, isUnit_ω₀.mul hη, by ring⟩

lemma unit_form_mul_inv {v : R}
    (hv : ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ v = ω₀ ^ r * η ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ ω_inv * v = ω₀ ^ r * η ^ 5 := by
  obtain ⟨r, hr, η, hη, rfl⟩ := hv
  rw [Finset.mem_range] at hr
  interval_cases r
  · refine ⟨4, by simp, ω_inv * η, isUnit_ω_inv.mul hη, ?_⟩
    have h4 : ω₀ ^ 4 * ω_inv ^ 5 = ω_inv := by
      calc ω₀ ^ 4 * ω_inv ^ 5 = (ω₀ * ω_inv) ^ 4 * ω_inv := by ring
        _ = ω_inv := by rw [ω₀_mul_inv]; ring
    calc ω_inv * (ω₀ ^ 0 * η ^ 5) = ω_inv * η ^ 5 := by ring
      _ = (ω₀ ^ 4 * ω_inv ^ 5) * η ^ 5 := by rw [h4]
      _ = ω₀ ^ 4 * (ω_inv * η) ^ 5 := by ring
  · refine ⟨0, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 1 * η ^ 5) = (ω₀ * ω_inv) * η ^ 5 := by ring
      _ = ω₀ ^ 0 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨1, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 2 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 1 * η ^ 5) := by ring
      _ = ω₀ ^ 1 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨2, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 3 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 2 * η ^ 5) := by ring
      _ = ω₀ ^ 2 * η ^ 5 := by rw [ω₀_mul_inv]; ring
  · refine ⟨3, by simp, η, hη, ?_⟩
    calc ω_inv * (ω₀ ^ 4 * η ^ 5) = (ω₀ * ω_inv) * (ω₀ ^ 3 * η ^ 5) := by ring
      _ = ω₀ ^ 3 * η ^ 5 := by rw [ω₀_mul_inv]; ring

lemma unit_form_aux : ∀ n : ℕ, ∀ u : R, u.re.natAbs + u.im.natAbs = n →
    (u.norm = 1 ∨ u.norm = -1) →
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ u = ω₀ ^ r * η ^ 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hnorm
    set x := u.re
    set y := u.im
    have hu : u = ⟨x, y⟩ := (QuadraticAlgebra.mk_eta u).symm
    have hxy : x * x + 1 * x * y - 1 * y * y = 1 ∨ x * x + 1 * x * y - 1 * y * y = -1 := hnorm
    by_cases hy0 : y = 0
    · rcases hxy with h1 | h1
      · rw [hy0] at h1
        have hx1 : x = 1 ∨ x = -1 := sq_eq_one_iff.mp (by linarith)
        rcases hx1 with hx1 | hx1
        · exact ⟨0, by simp, 1, isUnit_one, by rw [hu, hx1, hy0]; ext <;> simp⟩
        · refine ⟨0, by simp, -1, isUnit_one.neg, ?_⟩
          rw [show (-1 : R) ^ 5 = -1 by ring, hu, hx1, hy0]
          ext <;> simp
      · exfalso
        rw [hy0] at h1
        nlinarith [sq_nonneg x]
    · by_cases hx0 : x = 0
      · rcases hxy with h1 | h1
        · exfalso
          rw [hx0] at h1
          nlinarith [sq_nonneg y]
        · rw [hx0] at h1
          have hy1 : y = 1 ∨ y = -1 := sq_eq_one_iff.mp (by linarith)
          rcases hy1 with hy1 | hy1
          · exact ⟨1, by simp, 1, isUnit_one, by rw [hu, hx0, hy1]; ext <;> simp [ω₀]⟩
          · refine ⟨1, by simp, -1, isUnit_one.neg, ?_⟩
            rw [show (-1 : R) ^ 5 = -1 by ring, hu, hx0, hy1]
            ext <;> simp [ω₀]
      · rcases lt_or_gt_of_ne hx0 with hxneg | hxpos <;>
        rcases lt_or_gt_of_ne hy0 with hyneg | hypos
        · set u' := ω_inv * (-u)
          have hu'_eq : u' = ⟨x - y, -x⟩ := by
            dsimp [u']; rw [hu]; ext
            · simp [ω_inv]; ring
            · simp [ω_inv]
          have hxley : y ≤ x := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hinv_n : ω_inv.norm = -1 := by decide
            rw [map_mul, QuadraticAlgebra.norm_neg, hinv_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_neg (unit_form_mul_ω₀ (ih _ hlt u' rfl hu'_norm))
          have heq : -(ω₀ * u') = u := by
            dsimp [u']
            calc -(ω₀ * (ω_inv * -u)) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω₀ * (-u)
          have hu'_eq : u' = ⟨-y, -x - y⟩ := by
            dsimp [u']; rw [hu]; ext
            · simp [ω₀]
            · simp [ω₀]; ring
          have hy_le : y ≤ -x := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hω_n : ω₀.norm = -1 := by decide
            rw [map_mul, QuadraticAlgebra.norm_neg, hω_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_neg (unit_form_mul_inv (ih _ hlt u' rfl hu'_norm))
          have heq : -(ω_inv * u') = u := by
            dsimp [u']
            calc -(ω_inv * (ω₀ * -u)) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω₀ * u
          have hu'_eq : u' = ⟨y, x + y⟩ := by
            dsimp [u']; rw [hu]; ext <;> simp [ω₀]
          have hxy_ge : 0 ≤ x + y := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hω_n : ω₀.norm = -1 := by decide
            rw [map_mul, hω_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_mul_inv (ih _ hlt u' rfl hu'_norm)
          have heq : ω_inv * u' = u := by
            dsimp [u']
            calc ω_inv * (ω₀ * u) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1
        · set u' := ω_inv * u
          have hu'_eq : u' = ⟨-x + y, x⟩ := by
            dsimp [u']; rw [hu]; ext <;> simp [ω_inv]
          have hxley : x ≤ y := by
            by_contra hlt
            have := not_le.mp hlt
            rcases hxy with h1 | h1 <;> nlinarith
          have hlt : u'.re.natAbs + u'.im.natAbs < n := by
            rw [← hn, hu'_eq]; dsimp only; omega
          have hu'_norm : u'.norm = 1 ∨ u'.norm = -1 := by
            have hinv_n : ω_inv.norm = -1 := by decide
            rw [map_mul, hinv_n]
            rcases hnorm with h | h <;> rw [h] <;> simp
          have h1 := unit_form_mul_ω₀ (ih _ hlt u' rfl hu'_norm)
          have heq : ω₀ * u' = u := by
            dsimp [u']
            calc ω₀ * (ω_inv * u) = (ω₀ * ω_inv) * u := by ring
              _ = u := by rw [ω₀_mul_inv, one_mul]
          rwa [heq] at h1

lemma unit_form (u : R) (hu : IsUnit u) :
    ∃ r ∈ Finset.range 5, ∃ η : R, IsUnit η ∧ u = ω₀ ^ r * η ^ 5 := by
  have hn : IsUnit u.norm := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
  exact unit_form_aux _ u rfl (Int.isUnit_iff.mp hn)

/- ## Section 2: Dirichlet's 1825 Lemma and Second-Case Infinite Descent -/

lemma mk_pow5 (c d : ℤ) :
    (⟨c, d⟩ : R) ^ 5 =
      ⟨c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5,
       5 * d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4)⟩ := by
  ext <;> simp [pow_succ, pow_zero] <;> ring

lemma isCoprime_two_of_odd {n : ℤ} (h : Odd n) : IsCoprime n 2 := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨1, -k, by ring⟩

lemma zmod2_im_zero : ∀ c d : ZMod 2,
    d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4) = 0 → d = 0 := by
  decide

theorem dirichlet_lemma {P Q w : ℤ} (hcop : IsCoprime P Q) (h5P : ¬ (5 : ℤ) ∣ P)
    (h5Q : (5 : ℤ) ∣ Q) (hpar : Odd (P + Q)) (hw : P ^ 2 - 5 * Q ^ 2 = w ^ 5) :
    ∃ a b : ℤ, P = a * (a ^ 4 + 50 * a ^ 2 * b ^ 2 + 125 * b ^ 4) ∧
      Q = 5 * b * (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) := by
  set ρ : R := ⟨P - Q, 2 * Q⟩
  set ρ' : R := star ρ
  have hprod : ρ * ρ' = (w : R) ^ 5 := by
    have hnorm : ρ.norm = P ^ 2 - 5 * Q ^ 2 := by
      simp only [QuadraticAlgebra.norm_def, ρ]
      ring
    calc ρ * ρ' = algebraMap ℤ R ρ.norm := (algebraMap_norm_eq_mul_star ρ).symm
      _ = algebraMap ℤ R (w ^ 5) := by rw [hnorm, hw]
      _ = (w : R) ^ 5 := by simp
  have hcop_ρ : IsCoprime ρ ρ' := by
    have hP5 : IsCoprime P 5 := isCoprime_five_of_not_dvd h5P
    have hA : IsCoprime (P ^ 2 - 5 * Q ^ 2) P := by
      have h1 : IsCoprime (5 * Q ^ 2) P := (hP5.symm.mul_left hcop.symm.pow_left)
      have h2 : IsCoprime (-(5 * Q ^ 2)) P := h1.neg_left
      have he : P ^ 2 - 5 * Q ^ 2 = -(5 * Q ^ 2) + P * P := by ring
      rw [he]
      exact h2.add_mul_left_left P
    have hB : IsCoprime (P ^ 2 - 5 * Q ^ 2) 2 := by
      apply isCoprime_two_of_odd
      obtain ⟨k, hk⟩ := hpar
      refine ⟨2 * k ^ 2 + 2 * k - 2 * k * Q - Q - 2 * Q ^ 2, ?_⟩
      have hP : P = 2 * k + 1 - Q := by omega
      rw [hP]; ring
    obtain ⟨A, B, hAB⟩ := hA.mul_right hB
    refine ⟨(A : R) * ρ' + B, B, ?_⟩
    have h1 : ((A * (P ^ 2 - 5 * Q ^ 2) + B * (P * 2) : ℤ) : R) = 1 := by
      rw [hAB]; simp
    have hsum : ρ + ρ' = ((P * 2 : ℤ) : R) := by
      ext
      · simp [ρ, ρ']; ring
      · simp [ρ, ρ']
    have hmul : ρ * ρ' = ((P ^ 2 - 5 * Q ^ 2 : ℤ) : R) := by
      rw [hprod, hw]; push_cast; rfl
    calc ((A : R) * ρ' + B) * ρ + (B : R) * ρ'
        = (A : R) * (ρ * ρ') + (B : R) * (ρ + ρ') := by ring
      _ = ((A * (P ^ 2 - 5 * Q ^ 2) + B * (P * 2) : ℤ) : R) := by
          rw [hmul, hsum]; push_cast; ring
      _ = 1 := h1
  obtain ⟨γ0, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow' hcop_ρ hprod
  obtain ⟨r, hr, η, -, hη⟩ := unit_form (u0 : R) u0.isUnit
  set γ : R := γ0 * η
  have hρ : ρ = ω₀ ^ r * γ ^ 5 := by
    calc ρ = γ0 ^ 5 * (u0 : R) := hu0.symm
      _ = γ0 ^ 5 * (ω₀ ^ r * η ^ 5) := by rw [hη]
      _ = ω₀ ^ r * γ ^ 5 := by dsimp [γ]; ring
  set c := γ.re
  set d := γ.im
  have hγ_mk : γ = ⟨c, d⟩ := (QuadraticAlgebra.mk_eta γ).symm
  set X5 := c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5
  set Y5 := d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4)
  have hγ5 : γ ^ 5 = ⟨X5, 5 * Y5⟩ := by
    rw [hγ_mk, mk_pow5]
    dsimp [X5, Y5]
    ext
    · simp
    · simp; ring
  rw [hγ5] at hρ
  obtain ⟨Q', rfl⟩ := h5Q
  have h5_not_re : ¬ (5 : ℤ) ∣ (P - 5 * Q') := by
    intro hd
    exact h5P (by obtain ⟨m, hm⟩ := hd; exact ⟨m + Q', by omega⟩)
  rw [Finset.mem_range] at hr
  have hr0 : r = 0 := by
    interval_cases r
    · rfl
    · exfalso
      have hre : P - 5 * Q' = 5 * Y5 := by
        have := congr_arg QuadraticAlgebra.re hρ
        simp [ρ, ω₀] at this; linarith
      exact h5_not_re ⟨Y5, hre⟩
    · exfalso
      have hre : P - 5 * Q' = X5 + 5 * Y5 := by
        have := congr_arg QuadraticAlgebra.re hρ
        simp [ρ, ω₀, pow_two] at this; linarith
      have him : 10 * Q' = X5 + 10 * Y5 := by
        have := congr_arg QuadraticAlgebra.im hρ
        simp [ρ, ω₀, pow_two] at this; linarith
      exact h5_not_re ⟨2 * Q' - Y5, by omega⟩
    · exfalso
      have hre : P - 5 * Q' = X5 + 10 * Y5 := by
        have := congr_arg QuadraticAlgebra.re hρ
        simp [ρ, ω₀, pow_succ, pow_zero] at this; linarith
      have him : 10 * Q' = 2 * X5 + 15 * Y5 := by
        have := congr_arg QuadraticAlgebra.im hρ
        simp [ρ, ω₀, pow_succ, pow_zero] at this; linarith
      have h5X : (5 : ℤ) ∣ 2 * X5 := ⟨2 * Q' - 3 * Y5, by omega⟩
      rcases Int.Prime.dvd_mul' Nat.prime_five h5X with h2 | hX
      · norm_num at h2
      · obtain ⟨k, hk⟩ := hX
        exact h5_not_re ⟨k + 2 * Y5, by omega⟩
    · exfalso
      have hre : P - 5 * Q' = 2 * X5 + 15 * Y5 := by
        have := congr_arg QuadraticAlgebra.re hρ
        simp [ρ, ω₀, pow_succ, pow_zero] at this; linarith
      have him : 10 * Q' = 3 * X5 + 25 * Y5 := by
        have := congr_arg QuadraticAlgebra.im hρ
        simp [ρ, ω₀, pow_succ, pow_zero] at this; linarith
      have h5X : (5 : ℤ) ∣ 3 * X5 := ⟨2 * Q' - 5 * Y5, by omega⟩
      rcases Int.Prime.dvd_mul' Nat.prime_five h5X with h3 | hX
      · norm_num at h3
      · obtain ⟨k, hk⟩ := hX
        exact h5_not_re ⟨2 * k + 3 * Y5, by omega⟩
  subst hr0
  simp only [pow_zero, one_mul] at hρ
  have hre : P - 5 * Q' = X5 := congr_arg QuadraticAlgebra.re hρ
  have him : 2 * Q' = Y5 := by
    have := congr_arg QuadraticAlgebra.im hρ
    simp only [ρ] at this
    omega
  have hd_dvd : (2 : ℤ) ∣ d := by
    change ((2 : ℕ) : ℤ) ∣ d
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply zmod2_im_zero (c : ZMod 2) (d : ZMod 2)
    have hY2 : (Y5 : ZMod 2) = 0 := by
      rw [← him]; push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    dsimp [Y5] at hY2
    push_cast at hY2
    exact hY2
  obtain ⟨b, hb⟩ := hd_dvd
  refine ⟨c + b, b, ?_, ?_⟩
  · have hX_eq : 2 * X5 + 5 * Y5 =
        2 * ((c + b) * ((c + b) ^ 4 + 50 * (c + b) ^ 2 * b ^ 2 + 125 * b ^ 4)) := by
      dsimp [X5, Y5]; rw [hb]; ring
    linarith [hre, him, hX_eq]
  · have hY_eq : Y5 = 2 * b * ((c + b) ^ 4 + 10 * (c + b) ^ 2 * b ^ 2 + 5 * b ^ 4) := by
      dsimp [Y5]; rw [hb]; ring
    linarith [him, hY_eq]

lemma pow5_of_coprime_int {a b c : ℤ} (h : IsCoprime a b) (habc : a * b = c ^ 5) :
    ∃ d : ℤ, a = d ^ 5 :=
  Int.eq_pow_of_mul_eq_pow_odd_left h (by decide) habc

lemma odd_add_of_odd_PQ5 {a b : ℤ}
    (h : Odd (a * (a ^ 4 + 50 * a ^ 2 * b ^ 2 + 125 * b ^ 4) +
      5 * b * (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4))) : Odd (a + b) := by
  rw [odd_iff_zmod2] at h ⊢
  push_cast at h ⊢
  revert h
  generalize (a : ZMod 2) = x, (b : ZMod 2) = y
  revert x y; decide

def Eq2 (a b Z : ℤ) (M N : ℕ) : Prop :=
  1 ≤ M ∧ 1 ≤ N ∧ IsCoprime a b ∧ Odd (a + b) ∧ ¬ (5 : ℤ) ∣ a ∧ b ≠ 0 ∧ IsCoprime Z 10 ∧
    b * (a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4) = 2 ^ M * 5 ^ N * Z ^ 5

theorem no_eq2_aux : ∀ n : ℕ, ∀ a b Z : ℤ, ∀ M N : ℕ, b.natAbs = n → Eq2 a b Z M N → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b Z M N hn ⟨hM, hN, hcop, hodd, h5a, hb0, hZ10, heq⟩
    set Q := a ^ 4 + 10 * a ^ 2 * b ^ 2 + 5 * b ^ 4
    have hQ_odd : Odd Q := by
      rw [odd_iff_zmod2] at hodd ⊢
      dsimp [Q]
      push_cast at hodd ⊢
      revert hodd
      generalize (a : ZMod 2) = x, (b : ZMod 2) = y
      revert x y; decide
    have h5Q : ¬ (5 : ℤ) ∣ Q := by
      intro hd
      have h5a4 : (5 : ℤ) ∣ a ^ 4 := by
        obtain ⟨k, hk⟩ := hd
        exact ⟨k - 2 * a ^ 2 * b ^ 2 - b ^ 4, by dsimp [Q] at hk; linarith⟩
      exact h5a (Int.Prime.dvd_pow' Nat.prime_five h5a4)
    have hQ2 : IsCoprime Q 2 := isCoprime_two_of_odd hQ_odd
    have hQ5 : IsCoprime Q 5 := isCoprime_five_of_not_dvd h5Q
    have hQ_25 : IsCoprime Q (2 ^ M * 5 ^ N) := hQ2.pow_right.mul_right hQ5.pow_right
    have hdvd_b : (2 ^ M * 5 ^ N : ℤ) ∣ b := by
      refine hQ_25.symm.dvd_of_dvd_mul_right ?_
      exact ⟨Z ^ 5, heq⟩
    obtain ⟨b', hb'⟩ := hdvd_b
    have h25_ne : (2 ^ M * 5 ^ N : ℤ) ≠ 0 := by positivity
    have heq' : b' * Q = Z ^ 5 := by
      apply mul_left_cancel₀ h25_ne
      calc 2 ^ M * 5 ^ N * (b' * Q) = (2 ^ M * 5 ^ N * b') * Q := by ring
        _ = b * Q := by rw [← hb']
        _ = 2 ^ M * 5 ^ N * Z ^ 5 := heq
    have hbQ : IsCoprime b Q := by
      have hba4 : IsCoprime b (a ^ 4) := hcop.symm.pow_right
      have he : Q = a ^ 4 + b * (10 * a ^ 2 * b + 5 * b ^ 3) := by dsimp [Q]; ring
      rw [he]
      exact hba4.add_mul_left_right _
    have hb'Q : IsCoprime b' Q := by
      rw [hb'] at hbQ
      exact hbQ.of_mul_left_right
    obtain ⟨c, hc⟩ := pow5_of_coprime_int hb'Q heq'
    obtain ⟨d, hd⟩ := pow5_of_coprime_int hb'Q.symm (by rw [mul_comm]; exact heq')
    have hb_eq : b = 2 ^ M * 5 ^ N * c ^ 5 := by rw [hb', hc]
    have hc0 : c ≠ 0 := by
      rintro rfl; apply hb0; rw [hb_eq]; ring
    have hc10 : IsCoprime (c ^ 2) 10 := by
      have hZ5_10 : IsCoprime (Z ^ 5) 10 := hZ10.pow_left
      rw [← heq', hc] at hZ5_10
      obtain ⟨u1, u2, hu12⟩ := hZ5_10.of_mul_left_left
      have hc_10 : IsCoprime c 10 := ⟨u1 * c ^ 4, u2, by linear_combination hu12⟩
      exact hc_10.pow_left
    have h5b : (5 : ℤ) ∣ b := by
      refine ⟨2 ^ M * 5 ^ (N - 1) * c ^ 5, ?_⟩
      rw [hb_eq]
      have hN' : 5 ^ N = (5 : ℤ) * 5 ^ (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
      rw [hN']; ring
    have h2b : Even b := by
      refine ⟨2 ^ (M - 1) * 5 ^ N * c ^ 5, ?_⟩
      rw [hb_eq]
      have hM' : 2 ^ M = (2 : ℤ) * 2 ^ (M - 1) := by
        conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
      rw [hM']; ring
    set P1 := a ^ 2 + 5 * b ^ 2
    set R1 := 2 * b ^ 2
    have hPR_odd : Odd (P1 + R1) := by
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨m, hm⟩ := h2b
      refine ⟨2 * (k - m) ^ 2 + 2 * (k - m) + 14 * m ^ 2, ?_⟩
      have ha : a = 2 * (k - m) + 1 := by omega
      dsimp [P1, R1]; rw [ha, hm]; ring
    have h5P1 : ¬ (5 : ℤ) ∣ P1 := by
      intro hd
      have h5a2 : (5 : ℤ) ∣ a ^ 2 := by
        obtain ⟨k, hk⟩ := hd
        exact ⟨k - b ^ 2, by dsimp [P1] at hk; linarith⟩
      exact h5a (five_dvd_of_sq_dvd h5a2)
    have h5R1 : (5 : ℤ) ∣ R1 := by
      obtain ⟨k, hk⟩ := h5b
      exact ⟨10 * k ^ 2, by dsimp [R1]; rw [hk]; ring⟩
    have hcop_PR : IsCoprime P1 R1 := by
      have hP1_b : IsCoprime P1 b := by
        have he : P1 = a ^ 2 + b * (5 * b) := by dsimp [P1]; ring
        rw [he]
        exact hcop.pow_left.add_mul_left_left _
      have hP1_2 : IsCoprime P1 2 := by
        apply isCoprime_two_of_odd
        obtain ⟨k, hk⟩ := hPR_odd
        exact ⟨k - b ^ 2, by dsimp [R1] at hk; omega⟩
      exact hP1_2.mul_right hP1_b.pow_right
    have hd5 : P1 ^ 2 - 5 * R1 ^ 2 = d ^ 5 := by
      have he : P1 ^ 2 - 5 * R1 ^ 2 = Q := by dsimp [P1, R1, Q]; ring
      rw [he, hd]
    obtain ⟨a1, b1, ha1, hb1⟩ := dirichlet_lemma hcop_PR h5P1 h5R1 hPR_odd hd5
    have hcop1 : IsCoprime a1 b1 := by
      have h := hcop_PR
      rw [ha1, hb1] at h
      exact h.of_mul_left_left.of_mul_right_left.of_mul_right_right
    have hodd1 : Odd (a1 + b1) := by
      apply odd_add_of_odd_PQ5
      rw [← ha1, ← hb1]
      exact hPR_odd
    have h5a1 : ¬ (5 : ℤ) ∣ a1 := by
      intro hd
      exact h5P1 (ha1 ▸ dvd_mul_of_dvd_left hd _)
    have ha1_ne : a1 ≠ 0 := fun h0 => h5a1 (by simp [h0])
    set Q1 := a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4
    have hQ1_pos : 1 ≤ Q1 := by
      have : 0 < a1 ^ 2 := sq_pos_of_ne_zero ha1_ne
      have : 1 ≤ a1 ^ 4 := by nlinarith
      dsimp [Q1]
      nlinarith [sq_nonneg (a1 * b1), sq_nonneg (b1 ^ 2)]
    have hb1_pos : 0 < b1 := by
      have hR1_pos : 0 < R1 := by dsimp [R1]; positivity
      rw [hb1] at hR1_pos
      nlinarith
    have hb1_lt : b1.natAbs < n := by
      have hb1_2 : b1 ^ 2 ≤ b1 ^ 4 := by nlinarith [sq_nonneg (b1 - 1)]
      have h5b1_sq : 5 * b1 ^ 2 ≤ 2 * b ^ 2 := by
        have h1 : b1 ≤ Q1 := by dsimp [Q1]; nlinarith
        have h2 : 5 * b1 ^ 2 ≤ 5 * b1 * Q1 := by nlinarith
        linarith [hb1]
      have hbsq : b1 ^ 2 < b ^ 2 := by nlinarith
      have hlt_abs : |b1| < |b| := by
        rw [← sq_lt_sq]
        exact hbsq
      rw [← hn, ← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
      exact hlt_abs
    have heq1 : b1 * Q1 = 2 ^ (2 * M + 1) * 5 ^ (2 * N - 1) * (c ^ 2) ^ 5 := by
      have h5pow : (5 : ℤ) ^ (2 * N) = 5 * 5 ^ (2 * N - 1) := by
        conv_lhs => rw [show 2 * N = (2 * N - 1) + 1 by omega, pow_succ']
      have hR : 5 * (b1 * Q1) = 5 * (2 ^ (2 * M + 1) * 5 ^ (2 * N - 1) * (c ^ 2) ^ 5) := by
        calc 5 * (b1 * Q1) = R1 := by dsimp [Q1]; linarith [hb1]
          _ = 2 * (2 ^ M * 5 ^ N * c ^ 5) ^ 2 := by dsimp [R1]; rw [hb_eq]
          _ = 2 * 2 ^ (2 * M) * 5 ^ (2 * N) * (c ^ 2) ^ 5 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
              ring_nf
          _ = 5 * (2 ^ (2 * M + 1) * 5 ^ (2 * N - 1) * (c ^ 2) ^ 5) := by
              rw [h5pow, pow_succ]; ring
      linarith
    exact ih _ hb1_lt a1 b1 (c ^ 2) (2 * M + 1) (2 * N - 1) rfl
      ⟨by omega, by omega, hcop1, hodd1, h5a1, hb1_pos.ne', hc10, heq1⟩

theorem no_sol_case2 {x y Z : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n)
    (hcop : IsCoprime x y) (hZ10 : IsCoprime Z 10) (hZ0 : Z ≠ 0) :
    x ^ 5 + y ^ 5 ≠ 2 ^ m * 5 ^ n * Z ^ 5 := by
  intro h
  have hxy_even : Even (x + y) := by
    have hm' : 2 ^ m = (2 : ℤ) * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h2 : Even (x ^ 5 + y ^ 5) := ⟨2 ^ (m - 1) * 5 ^ n * Z ^ 5, by rw [h, hm']; ring⟩
    rw [Int.even_add, Int.even_pow' (by norm_num), Int.even_pow' (by norm_num)] at h2
    rwa [Int.even_add]
  obtain ⟨u, hu⟩ := hxy_even
  have hxodd : Odd x := by
    rcases Int.even_or_odd x with hx | hx
    · exfalso
      have hy : Even y := by obtain ⟨r, hr⟩ := hx; exact ⟨u - r, by omega⟩
      have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
      have hd : (2 : ℤ) ∣ (Int.gcd x y : ℤ) := Int.dvd_coe_gcd hx.two_dvd hy.two_dvd
      rw [hg] at hd; norm_num at hd
    · exact hx
  set v := x - u
  have hx' : x = u + v := by omega
  have hy' : y = u - v := by omega
  have hpar : Odd (u + v) := hx' ▸ hxodd
  have huv : IsCoprime u v := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a + b, a - b, by rw [← hab, hx', hy']; ring⟩
  have h5_xy : (5 : ℤ) ∣ (x + y) := by
    have hn' : 5 ^ n = (5 : ℤ) * 5 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h5_pow : (5 : ℤ) ∣ (x + y) ^ 5 := by
      refine ⟨2 ^ m * 5 ^ (n - 1) * Z ^ 5 + x * y * (x + y) * (x ^ 2 + x * y + y ^ 2), ?_⟩
      calc (x + y) ^ 5 = (x ^ 5 + y ^ 5) + 5 * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2)) := by ring
        _ = 2 ^ m * 5 ^ n * Z ^ 5 + 5 * (x * y * (x + y) * (x ^ 2 + x * y + y ^ 2)) := by rw [h]
        _ = 5 * (2 ^ m * 5 ^ (n - 1) * Z ^ 5 + x * y * (x + y) * (x ^ 2 + x * y + y ^ 2)) := by
            rw [hn']; ring
    exact Int.Prime.dvd_pow' Nat.prime_five h5_pow
  have h5u : (5 : ℤ) ∣ u := by
    have h2u : (5 : ℤ) ∣ 2 * u := by rwa [show 2 * u = x + y by omega]
    rcases Int.Prime.dvd_mul' Nat.prime_five h2u with h2 | h5
    · norm_num at h2
    · exact h5
  obtain ⟨U, rfl⟩ := h5u
  have h5v : ¬ (5 : ℤ) ∣ v := by
    intro hd
    exact not_isUnit_five (huv.isUnit_of_dvd' (dvd_mul_right 5 U) hd)
  have hUv : IsCoprime U v := huv.of_mul_left_right
  have hU_odd : Odd (U + v) := by
    obtain ⟨k, hk⟩ := hpar
    exact ⟨k - 2 * U, by omega⟩
  set Q' := v ^ 4 + 50 * U ^ 2 * v ^ 2 + 125 * U ^ 4
  have heqU : U * Q' = 2 ^ (m - 1) * 5 ^ (n - 2) * Z ^ 5 := by
    have hm' : 2 ^ m = (2 : ℤ) * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hn' : (5 : ℤ) ^ n = 25 * 5 ^ (n - 2) := by
      calc (5 : ℤ) ^ n = 5 ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel (by omega)]
        _ = 25 * 5 ^ (n - 2) := by rw [pow_add]; ring
    have h50 : 50 * (U * Q') = 50 * (2 ^ (m - 1) * 5 ^ (n - 2) * Z ^ 5) := by
      calc 50 * (U * Q') = (5 * U + v) ^ 5 + (5 * U - v) ^ 5 := by dsimp [Q']; ring
        _ = x ^ 5 + y ^ 5 := by rw [← hx', ← hy']
        _ = 2 ^ m * 5 ^ n * Z ^ 5 := h
        _ = 50 * (2 ^ (m - 1) * 5 ^ (n - 2) * Z ^ 5) := by rw [hm', hn']; ring
    linarith
  have hQ'_odd : Odd Q' := by
    rw [odd_iff_zmod2] at hU_odd ⊢
    dsimp [Q']
    push_cast at hU_odd ⊢
    revert hU_odd
    generalize (U : ZMod 2) = x1, (v : ZMod 2) = y1
    revert x1 y1; decide
  have h5Q' : ¬ (5 : ℤ) ∣ Q' := by
    intro hd
    have h5v4 : (5 : ℤ) ∣ v ^ 4 := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨k - 10 * U ^ 2 * v ^ 2 - 25 * U ^ 4, by dsimp [Q'] at hk; linarith⟩
    exact h5v (Int.Prime.dvd_pow' Nat.prime_five h5v4)
  have hQ'2 : IsCoprime Q' 2 := isCoprime_two_of_odd hQ'_odd
  have hQ'5 : IsCoprime Q' 5 := isCoprime_five_of_not_dvd h5Q'
  have hQ'_25 : IsCoprime Q' (2 ^ (m - 1) * 5 ^ (n - 2)) := hQ'2.pow_right.mul_right hQ'5.pow_right
  have hdvd_U : (2 ^ (m - 1) * 5 ^ (n - 2) : ℤ) ∣ U := by
    refine hQ'_25.symm.dvd_of_dvd_mul_right ?_
    exact ⟨Z ^ 5, heqU⟩
  obtain ⟨U', hU'⟩ := hdvd_U
  have h25_ne : (2 ^ (m - 1) * 5 ^ (n - 2) : ℤ) ≠ 0 := by positivity
  have heqU' : U' * Q' = Z ^ 5 := by
    apply mul_left_cancel₀ h25_ne
    calc 2 ^ (m - 1) * 5 ^ (n - 2) * (U' * Q') = U * Q' := by rw [hU']; ring
      _ = 2 ^ (m - 1) * 5 ^ (n - 2) * Z ^ 5 := heqU
  have hUQ' : IsCoprime U Q' := by
    have he : Q' = v ^ 4 + U * (50 * U * v ^ 2 + 125 * U ^ 3) := by dsimp [Q']; ring
    rw [he]
    exact hUv.pow_right.add_mul_left_right _
  have hU'Q' : IsCoprime U' Q' := by
    rw [hU'] at hUQ'
    exact hUQ'.of_mul_left_right
  obtain ⟨t, ht⟩ := pow5_of_coprime_int hU'Q' heqU'
  obtain ⟨w, hw⟩ := pow5_of_coprime_int hU'Q'.symm (by rw [mul_comm]; exact heqU')
  have hU_eq : U = 2 ^ (m - 1) * 5 ^ (n - 2) * t ^ 5 := by rw [hU', ht]
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hZ0
    rw [ht, zero_pow (by norm_num), zero_mul] at heqU'
    exact pow_eq_zero_iff (by norm_num) |>.mp heqU'.symm
  have ht10 : IsCoprime (t ^ 2) 10 := by
    have hZ5_10 : IsCoprime (Z ^ 5) 10 := hZ10.pow_left
    rw [← heqU', ht] at hZ5_10
    obtain ⟨u1, u2, hu12⟩ := hZ5_10.of_mul_left_left
    have ht_10 : IsCoprime t 10 := ⟨u1 * t ^ 4, u2, by linear_combination hu12⟩
    exact ht_10.pow_left
  set P2 := v ^ 2 + 25 * U ^ 2
  set R2 := 10 * U ^ 2
  have hPR2_odd : Odd (P2 + R2) := by
    obtain ⟨k, hk⟩ := hU_odd
    rcases Int.even_or_odd U with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hv' : v = 2 * (k - j) + 1 := by omega
      exact ⟨2 * (k - j) ^ 2 + 2 * (k - j) + 70 * j ^ 2, by dsimp [P2, R2]; rw [hj, hv']; ring⟩
    · have hv' : v = 2 * (k - j) := by omega
      exact ⟨2 * (k - j) ^ 2 + 70 * j ^ 2 + 70 * j + 17, by dsimp [P2, R2]; rw [hj, hv']; ring⟩
  have h5P2 : ¬ (5 : ℤ) ∣ P2 := by
    intro hd
    have h5v2 : (5 : ℤ) ∣ v ^ 2 := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨k - 5 * U ^ 2, by dsimp [P2] at hk; linarith⟩
    exact h5v (five_dvd_of_sq_dvd h5v2)
  have h5R2 : (5 : ℤ) ∣ R2 := ⟨2 * U ^ 2, by dsimp [R2]; ring⟩
  have hcop_PR2 : IsCoprime P2 R2 := by
    have hP2_U : IsCoprime P2 U := by
      have he : P2 = v ^ 2 + U * (25 * U) := by dsimp [P2]; ring
      rw [he]
      exact hUv.symm.pow_left.add_mul_left_left _
    have hP2_2 : IsCoprime P2 2 := by
      apply isCoprime_two_of_odd
      obtain ⟨k, hk⟩ := hPR2_odd
      exact ⟨k - 5 * U ^ 2, by dsimp [R2] at hk; omega⟩
    have hP2_5 : IsCoprime P2 5 := isCoprime_five_of_not_dvd h5P2
    have h10 : R2 = (2 * 5) * U ^ 2 := by ring
    rw [h10]
    exact (hP2_2.mul_right hP2_5).mul_right hP2_U.pow_right
  have hw5 : P2 ^ 2 - 5 * R2 ^ 2 = w ^ 5 := by
    have he : P2 ^ 2 - 5 * R2 ^ 2 = Q' := by dsimp [P2, R2, Q']; ring
    rw [he, hw]
  obtain ⟨a1, b1, ha1, hb1⟩ := dirichlet_lemma hcop_PR2 h5P2 h5R2 hPR2_odd hw5
  have hcop1 : IsCoprime a1 b1 := by
    have hc := hcop_PR2
    rw [ha1, hb1] at hc
    exact hc.of_mul_left_left.of_mul_right_left.of_mul_right_right
  have hodd1 : Odd (a1 + b1) := by
    apply odd_add_of_odd_PQ5
    rw [← ha1, ← hb1]
    exact hPR2_odd
  have h5a1 : ¬ (5 : ℤ) ∣ a1 := fun hd => h5P2 (ha1 ▸ dvd_mul_of_dvd_left hd _)
  have hU0 : U ≠ 0 := by
    rw [hU_eq]
    exact mul_ne_zero (by positivity) (pow_ne_zero 5 ht0)
  have hb1_ne : b1 ≠ 0 := by
    rintro rfl
    have hR0 : R2 = 0 := by rw [hb1]; ring
    dsimp [R2] at hR0
    exact hU0 (by nlinarith)
  have heq1 : b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4) =
      2 ^ (2 * m - 1) * 5 ^ (2 * (n - 2)) * (t ^ 2) ^ 5 := by
    have h2pow : 2 * (2 : ℤ) ^ (2 * (m - 1)) = 2 ^ (2 * m - 1) := by
      conv_rhs => rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_succ']
    have h5R : 5 * (b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) =
        5 * (2 ^ (2 * m - 1) * 5 ^ (2 * (n - 2)) * (t ^ 2) ^ 5) := by
      calc 5 * (b1 * (a1 ^ 4 + 10 * a1 ^ 2 * b1 ^ 2 + 5 * b1 ^ 4)) = R2 := by linarith [hb1]
        _ = 10 * (2 ^ (m - 1) * 5 ^ (n - 2) * t ^ 5) ^ 2 := by dsimp [R2]; rw [hU_eq]
        _ = 5 * ((2 * 2 ^ (2 * (m - 1))) * 5 ^ (2 * (n - 2)) * (t ^ 2) ^ 5) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            ring_nf
        _ = 5 * (2 ^ (2 * m - 1) * 5 ^ (2 * (n - 2)) * (t ^ 2) ^ 5) := by rw [h2pow]
    linarith
  exact no_eq2_aux _ a1 b1 (t ^ 2) (2 * m - 1) (2 * (n - 2)) rfl
    ⟨by omega, by omega, hcop1, hodd1, h5a1, hb1_ne, ht10, heq1⟩


/- ## Section 3: Cyclotomic Ring `𝓞 (CyclotomicField 5 ℚ)` -/

abbrev K5 := CyclotomicField 5 ℚ

instance : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
instance : IsCyclotomicExtension {5} ℚ K5 := CyclotomicField.isCyclotomicExtension 5 ℚ
instance : IsPrincipalIdealRing (𝓞 K5) := IsCyclotomicExtension.Rat.five_pid K5

lemma hζ5 : IsPrimitiveRoot (IsCyclotomicExtension.zeta 5 ℚ K5) 5 :=
  IsCyclotomicExtension.zeta_spec 5 ℚ K5

noncomputable abbrev ζ : 𝓞 K5 := hζ5.toInteger

lemma ζ_pow5 : ζ ^ 5 = 1 := hζ5.toInteger_isPrimitiveRoot.pow_eq_one

lemma ζ_ne_one : ζ ≠ 1 := hζ5.toInteger_isPrimitiveRoot.ne_one (by decide)

lemma ζ_cyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ζ_ne_one)
  calc (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = ζ ^ 5 - 1 := by ring
    _ = 0 := by rw [ζ_pow5, sub_self]
    _ = (ζ - 1) * 0 := by rw [mul_zero]

lemma ζ4 : ζ ^ 4 = -1 - ζ - ζ ^ 2 - ζ ^ 3 := by linear_combination ζ_cyc
lemma ζ5 : ζ ^ 5 = 1 := ζ_pow5
lemma ζ6 : ζ ^ 6 = ζ := by
  calc ζ ^ 6 = ζ ^ 5 * ζ := by ring
    _ = ζ := by rw [ζ_pow5, one_mul]
lemma ζ7 : ζ ^ 7 = ζ ^ 2 := by
  calc ζ ^ 7 = ζ ^ 5 * ζ ^ 2 := by ring
    _ = ζ ^ 2 := by rw [ζ_pow5, one_mul]
lemma ζ8 : ζ ^ 8 = ζ ^ 3 := by
  calc ζ ^ 8 = ζ ^ 5 * ζ ^ 3 := by ring
    _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
lemma ζ9 : ζ ^ 9 = -1 - ζ - ζ ^ 2 - ζ ^ 3 := by
  calc ζ ^ 9 = ζ ^ 5 * ζ ^ 4 := by ring
    _ = -1 - ζ - ζ ^ 2 - ζ ^ 3 := by rw [ζ_pow5, one_mul, ζ4]
lemma ζ10 : ζ ^ 10 = 1 := by
  calc ζ ^ 10 = (ζ ^ 5) ^ 2 := by ring
    _ = 1 := by rw [ζ_pow5]; ring

lemma exists_coord5 (x : 𝓞 K5) :
    ∃ b0 b1 b2 b3 : ℤ, x = b0 + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3 := by
  obtain ⟨f, rfl⟩ := hζ5.integralPowerBasis.exists_eq_aeval' x
  rw [IsPrimitiveRoot.integralPowerBasis_gen]
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a0, a1, a2, a3, ha⟩ := hp
    obtain ⟨c0, c1, c2, c3, hc⟩ := hq
    refine ⟨a0 + c0, a1 + c1, a2 + c2, a3 + c3, ?_⟩
    rw [map_add, ha, hc]; push_cast; ring
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    induction n with
    | zero => exact ⟨c, 0, 0, 0, by simp⟩
    | succ n ih =>
      obtain ⟨b0, b1, b2, b3, hb⟩ := ih
      refine ⟨-b3, b0 - b3, b1 - b3, b2 - b3, ?_⟩
      rw [pow_succ, ← mul_assoc, hb]
      push_cast
      linear_combination (b3 : 𝓞 K5) * ζ_cyc

lemma coord5_zero {b0 b1 b2 b3 : ℤ}
    (h : (b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3 = 0) :
    b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 := by
  have hdim : hζ5.integralPowerBasis.dim = 4 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim]
    rfl
  let c : Fin 4 → ℤ := ![b0, b1, b2, b3]
  have hsum : ∑ i : Fin hζ5.integralPowerBasis.dim,
      c (finCongr hdim i) • hζ5.integralPowerBasis.basis i = 0 := by
    rw [← (finCongr hdim).symm.sum_comp]
    simp only [Equiv.apply_symm_apply, Fin.sum_univ_four, PowerBasis.basis_eq_pow,
      IsPrimitiveRoot.integralPowerBasis_gen]
    simpa [c, zsmul_eq_mul, pow_two] using h
  have hli := Fintype.linearIndependent_iff.mp hζ5.integralPowerBasis.basis.linearIndependent
    (fun i => c (finCongr hdim i)) hsum
  have hc : ∀ j : Fin 4, c j = 0 := fun j => by
    simpa using hli ((finCongr hdim).symm j)
  exact ⟨hc 0, hc 1, hc 2, hc 3⟩

lemma coord5_eq {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ}
    (h : (a0 : 𝓞 K5) + a1 * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3 =
         (b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have hz := coord5_zero (b0 := a0 - b0) (b1 := a1 - b1) (b2 := a2 - b2) (b3 := a3 - b3)
    (by push_cast; linear_combination h)
  omega

noncomputable def conj5 : 𝓞 K5 ≃+* 𝓞 K5 :=
  RingOfIntegers.mapRingEquiv
    (IsCyclotomicExtension.fromZetaAut (hζ5.pow_of_coprime 4 (by decide))
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))).toRingEquiv

lemma conj5_ζ : conj5 ζ = ζ ^ 4 := by
  apply Subtype.ext
  change (IsCyclotomicExtension.fromZetaAut (hζ5.pow_of_coprime 4 (by decide))
    (Polynomial.cyclotomic.irreducible_rat (by norm_num)))
      (IsCyclotomicExtension.zeta 5 ℚ K5) = _
  rw [IsCyclotomicExtension.fromZetaAut_spec]
  rfl

lemma conj5_involution (x : 𝓞 K5) : conj5 (conj5 x) = x := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 x
  have hζ4 : conj5 (ζ ^ 4) = ζ := by
    rw [map_pow, conj5_ζ, ← pow_mul]
    calc ζ ^ 16 = (ζ ^ 5) ^ 3 * ζ := by ring
      _ = ζ := by rw [ζ_pow5]; ring
  simp only [map_add, map_mul, map_pow, map_intCast, conj5_ζ, hζ4]

lemma sos4_bound {x y z w : ℤ}
    (h : (x - y) ^ 2 + (y - z) ^ 2 + (z - w) ^ 2 + (x - z) ^ 2 +
         (y - w) ^ 2 + (x - w) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 4) :
    -1 ≤ x ∧ x ≤ 1 := by
  have hx2 : 5 * x ^ 2 ≤ 8 := by
    have hid : 5 * x ^ 2 + (x - 2 * y) ^ 2 + (x - 2 * z) ^ 2 + (x - 2 * w) ^ 2 +
        2 * (y - z) ^ 2 + 2 * (z - w) ^ 2 + 2 * (y - w) ^ 2 = 8 := by
      linear_combination 2 * h
    linarith [sq_nonneg (x - 2 * y), sq_nonneg (x - 2 * z), sq_nonneg (x - 2 * w),
      sq_nonneg (y - z), sq_nonneg (z - w), sq_nonneg (y - w)]
  have hx1 : x ^ 2 ≤ 1 := by omega
  exact ⟨by by_contra! hc; nlinarith, by by_contra! hc; nlinarith⟩

lemma kronecker_unit5 {η : 𝓞 K5} (h : η * conj5 η = 1) :
    ∃ s : 𝓞 K5, (s = 1 ∨ s = -1) ∧ ∃ k ∈ Finset.range 5, η = s * ζ ^ k := by
  obtain ⟨b0, b1, b2, b3, hη_b⟩ := exists_coord5 η
  have ⟨a1, a2, a3, a4, hη⟩ : ∃ a1 a2 a3 a4 : ℤ,
      η = (a1 : 𝓞 K5) * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3 + a4 * ζ ^ 4 :=
    ⟨b1 - b0, b2 - b0, b3 - b0, -b0, by
      rw [hη_b]; push_cast; linear_combination (b0 : 𝓞 K5) * ζ_cyc⟩
  clear hη_b b0 b1 b2 b3
  have hconj : conj5 η = (a1 : 𝓞 K5) * ζ ^ 4 + a2 * ζ ^ 3 + a3 * ζ ^ 2 + a4 * ζ := by
    rw [hη]
    simp only [map_add, map_mul, map_pow, map_intCast, conj5_ζ]
    have h8 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by
      calc (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 := by ring
        _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
    have h12 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by
      calc (ζ ^ 4) ^ 3 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
        _ = ζ ^ 2 := by rw [ζ_pow5]; ring
    have h16 : (ζ ^ 4) ^ 4 = ζ := by
      calc (ζ ^ 4) ^ 4 = (ζ ^ 5) ^ 3 * ζ := by ring
        _ = ζ := by rw [ζ_pow5]; ring
    rw [h8, h12, h16]
  set C0 := a1 ^ 2 - a1 * a2 + a2 ^ 2 - a2 * a3 + a3 ^ 2 - a3 * a4 + a4 ^ 2
  set C2 := -a1 * a2 + a1 * a3 + a1 * a4 - a2 * a3 + a2 * a4 - a3 * a4
  have hprod : η * conj5 η = (C0 : 𝓞 K5) + 0 * ζ + C2 * ζ ^ 2 + C2 * ζ ^ 3 := by
    rw [hconj, hη]
    dsimp [C0, C2]
    push_cast
    ring_nf
    simp only [ζ8, ζ7, ζ6, ζ5, ζ4]
    ring
  have heq : (C0 : 𝓞 K5) + (0 : ℤ) * ζ + C2 * ζ ^ 2 + C2 * ζ ^ 3 =
      (1 : ℤ) + (0 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (0 : ℤ) * ζ ^ 3 := by
    simpa [hprod] using h
  obtain ⟨hC0, -, hC2, -⟩ := coord5_eq heq
  have hsos : (a1 - a2) ^ 2 + (a2 - a3) ^ 2 + (a3 - a4) ^ 2 + (a1 - a3) ^ 2 +
      (a2 - a4) ^ 2 + (a1 - a4) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 = 4 := by
    dsimp [C0, C2] at hC0 hC2
    linarith
  obtain ⟨ha1_lo, ha1_hi⟩ := sos4_bound hsos
  obtain ⟨ha2_lo, ha2_hi⟩ := sos4_bound (x := a2) (y := a1) (z := a3) (w := a4) (by linarith)
  obtain ⟨ha3_lo, ha3_hi⟩ := sos4_bound (x := a3) (y := a1) (z := a2) (w := a4) (by linarith)
  obtain ⟨ha4_lo, ha4_hi⟩ := sos4_bound (x := a4) (y := a1) (z := a2) (w := a3) (by linarith)
  clear C0 C2 hC0 hC2 hprod heq hconj h
  interval_cases a1 <;> interval_cases a2 <;> interval_cases a3 <;> interval_cases a4
  all_goals try { exfalso; norm_num at hsos }
  · exact ⟨1, Or.inl rfl, 0, by simp, by rw [hη]; push_cast; linear_combination -ζ_cyc⟩
  · exact ⟨-1, Or.inr rfl, 1, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, 2, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, 3, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, 4, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨1, Or.inl rfl, 4, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨1, Or.inl rfl, 3, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨1, Or.inl rfl, 2, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨1, Or.inl rfl, 1, by simp, by rw [hη]; push_cast; ring⟩
  · exact ⟨-1, Or.inr rfl, 0, by simp, by rw [hη]; push_cast; linear_combination ζ_cyc⟩

lemma five_eq_prod_zeta :
    (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) = (5 : 𝓞 K5) := by
  ring_nf
  simp only [ζ10, ζ9, ζ8, ζ5]
  ring

lemma pow5_sub_pow5_fac (x y : 𝓞 K5) :
    x ^ 5 - y ^ 5 =
      (x - y) * (x - ζ * y) * (x - ζ ^ 2 * y) * (x - ζ ^ 3 * y) * (x - ζ ^ 4 * y) := by
  ring_nf
  simp only [ζ10, ζ9, ζ8, ζ7, ζ6, ζ5, ζ4]
  ring

lemma pow5_cong_int (α : 𝓞 K5) : ∃ C : ℤ, ∃ q : 𝓞 K5, α ^ 5 = C + 5 * q := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 α
  have hadd : ∀ A B : 𝓞 K5, ∃ r : 𝓞 K5, (A + B) ^ 5 = A ^ 5 + B ^ 5 + 5 * r := fun A B =>
    ⟨A * B * (A + B) * (A ^ 2 + A * B + B ^ 2), by ring⟩
  obtain ⟨r1, hr1⟩ := hadd ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2) (b3 * ζ ^ 3)
  obtain ⟨r2, hr2⟩ := hadd ((b0 : 𝓞 K5) + b1 * ζ) (b2 * ζ ^ 2)
  obtain ⟨r3, hr3⟩ := hadd (b0 : 𝓞 K5) (b1 * ζ)
  refine ⟨b0 ^ 5 + b1 ^ 5 + b2 ^ 5 + b3 ^ 5, r1 + r2 + r3, ?_⟩
  rw [hr1, hr2, hr3, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    show 2 * 5 = 5 * 2 by rfl, show 3 * 5 = 5 * 3 by rfl, pow_mul, pow_mul, ζ_pow5]
  push_cast
  ring


lemma strip_two_five : ∀ n : ℕ, ∀ B : ℤ, B.natAbs = n → B ≠ 0 →
    ∃ a c : ℕ, ∃ B0 : ℤ, B0 ≠ 0 ∧ IsCoprime B0 10 ∧ B = 2 ^ a * 5 ^ c * B0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hB0
    by_cases h2 : (2 : ℤ) ∣ B
    · obtain ⟨B', rfl⟩ := h2
      have hB'0 : B' ≠ 0 := fun h0 => hB0 (by simp [h0])
      have hlt : B'.natAbs < n := by
        rw [← hn, Int.natAbs_mul]
        have : 0 < B'.natAbs := Int.natAbs_pos.mpr hB'0
        have h2a : (2 : ℤ).natAbs = 2 := rfl
        rw [h2a]
        omega
      obtain ⟨a, c, B0, h0, hcop, hB'⟩ := ih _ hlt B' rfl hB'0
      exact ⟨a + 1, c, B0, h0, hcop, by rw [hB', pow_succ]; ring⟩
    · by_cases h5 : (5 : ℤ) ∣ B
      · obtain ⟨B', rfl⟩ := h5
        have hB'0 : B' ≠ 0 := fun h0 => hB0 (by simp [h0])
        have hlt : B'.natAbs < n := by
          rw [← hn, Int.natAbs_mul]
          have : 0 < B'.natAbs := Int.natAbs_pos.mpr hB'0
          have h5a : (5 : ℤ).natAbs = 5 := rfl
          rw [h5a]
          omega
        obtain ⟨a, c, B0, h0, hcop, hB'⟩ := ih _ hlt B' rfl hB'0
        exact ⟨a, c + 1, B0, h0, hcop, by rw [hB', pow_succ]; ring⟩
      · refine ⟨0, 0, B, hB0, ?_, by simp⟩
        have hc2 : IsCoprime B 2 := (Prime.coprime_iff_not_dvd Int.prime_two).mpr h2 |>.symm
        have hc5 : IsCoprime B 5 := isCoprime_five_of_not_dvd h5
        simpa using hc2.mul_right hc5


/- ## Section 4: Arithmetic of `R = ℤ[(1 + √5)/2]` for the First Case (`5 ∤ z`) -/

def tr2 (a : R) : ℤ := 2 * a.re + a.im

lemma tr2_zero : tr2 0 = 0 := by simp [tr2]
lemma tr2_add (a b : R) : tr2 (a + b) = tr2 a + tr2 b := by simp [tr2]; ring
lemma tr2_sub (a b : R) : tr2 (a - b) = tr2 a - tr2 b := by simp [tr2]; ring
lemma tr2_neg (a : R) : tr2 (-a) = -tr2 a := by simp [tr2]; ring
lemma tr2_intCast (n : ℤ) : tr2 (n : R) = 2 * n := by simp [tr2]
lemma tr2_two_mul (a : R) : tr2 (2 * a) = 2 * tr2 a := by
  have h : (2 : R) * a = a + a := by ring
  rw [h, tr2_add]; ring

lemma tr2_pow5_int (a : R) :
    16 * tr2 (a ^ 5) = (tr2 a) ^ 5 + 50 * (tr2 a) ^ 3 * a.im ^ 2 + 125 * (tr2 a) * a.im ^ 4 := by
  have ha : a = ⟨a.re, a.im⟩ := (QuadraticAlgebra.mk_eta a).symm
  conv_lhs => rw [ha, mk_pow5]
  dsimp [tr2]
  ring

lemma tr2_pow5_mod25 (a : R) :
    16 * (tr2 (a ^ 5) : ZMod 25) = (tr2 a : ZMod 25) ^ 5 := by
  have h := congr_arg (Int.cast : ℤ → ZMod 25) (tr2_pow5_int a)
  push_cast at h
  have h50 : (50 : ZMod 25) = 0 := by decide
  have h125 : (125 : ZMod 25) = 0 := by decide
  rw [h50, h125] at h
  simpa using h

def sqrt5 : R := ⟨-1, 2⟩

lemma sqrt5_sq : sqrt5 ^ 2 = 5 := by
  ext <;> simp [sqrt5, sq]

lemma sqrt5_norm : sqrt5.norm = -5 := by decide

lemma sqrt5_dvd_iff (a : R) : sqrt5 ∣ a ↔ (5 : ℤ) ∣ tr2 a := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨q.im, ?_⟩
    simp [tr2, sqrt5]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨2 * k - a.re, k⟩, ?_⟩
    dsimp [tr2] at hk
    ext
    · simp [sqrt5]
    · simp [sqrt5]; omega

lemma norm_natAbs_eq_one_iff_isUnit (a : R) : a.norm.natAbs = 1 ↔ IsUnit a := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  omega

lemma prime_sqrt5 : Prime sqrt5 := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [← norm_natAbs_eq_one_iff_isUnit, sqrt5_norm]
    decide
  · intro a b hab
    have hn : a.norm.natAbs * b.norm.natAbs = 5 := by
      have h := congr_arg (fun z : R => z.norm.natAbs) hab
      rw [map_mul, Int.natAbs_mul, sqrt5_norm] at h
      exact h.symm
    rcases (Nat.dvd_prime Nat.prime_five).mp ⟨b.norm.natAbs, hn.symm⟩ with ha1 | ha5
    · exact Or.inl ((norm_natAbs_eq_one_iff_isUnit a).mp ha1)
    · rw [ha5] at hn
      have hb1 : b.norm.natAbs = 1 := by omega
      exact Or.inr ((norm_natAbs_eq_one_iff_isUnit b).mp hb1)

lemma isCoprime_five_R_of_not_sqrt5_dvd {a : R} (h : ¬ sqrt5 ∣ a) : IsCoprime a 5 := by
  have h1 : IsCoprime a sqrt5 := (prime_sqrt5.coprime_iff_not_dvd.mpr h).symm
  rw [← sqrt5_sq]
  exact h1.pow_right

lemma zmod4_norm_ne_two : ∀ x y : ZMod 4, x * x + 1 * x * y - 1 * y * y ≠ 2 := by decide

lemma norm_natAbs_ne_two (a : R) : a.norm.natAbs ≠ 2 := by
  intro h
  have h2 : a.norm = 2 ∨ a.norm = -2 := by omega
  have hz : (a.norm : ZMod 4) = 2 := by
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  have hdef : a.norm = a.re * a.re + 1 * a.re * a.im - 1 * a.im * a.im := rfl
  rw [hdef] at hz
  push_cast at hz
  exact zmod4_norm_ne_two (a.re : ZMod 4) (a.im : ZMod 4) hz

lemma prime_two_R : Prime (2 : R) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [← norm_natAbs_eq_one_iff_isUnit]
    have h2 : (2 : R).norm = 4 := by decide
    rw [h2]; decide
  · intro a b hab
    have hn : a.norm.natAbs * b.norm.natAbs = 4 := by
      have h := congr_arg (fun z : R => z.norm.natAbs) hab
      rw [map_mul, Int.natAbs_mul] at h
      have h2 : (2 : R).norm.natAbs = 4 := by decide
      rw [h2] at h
      exact h.symm
    by_cases ha1 : a.norm.natAbs = 1
    · exact Or.inl ((norm_natAbs_eq_one_iff_isUnit a).mp ha1)
    · by_cases hb1 : b.norm.natAbs = 1
      · exact Or.inr ((norm_natAbs_eq_one_iff_isUnit b).mp hb1)
      · exfalso
        have ha_pos : 0 < a.norm.natAbs := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
        have hb_pos : 0 < b.norm.natAbs := by
          by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
        have ha_ge2 : 2 ≤ a.norm.natAbs := by omega
        have hb_ge2 : 2 ≤ b.norm.natAbs := by omega
        have ha2 : a.norm.natAbs = 2 := by nlinarith
        exact norm_natAbs_ne_two a ha2

lemma two_dvd_R_iff (a : R) : (2 : R) ∣ a ↔ (2 : ℤ) ∣ a.re ∧ (2 : ℤ) ∣ a.im := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.re, by simp⟩, ⟨q.im, by simp⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r, i⟩, ?_⟩
    ext <;> simp [hr, hi]

lemma zmod2_pow5_add_R : ∀ a b c d : ZMod 2,
    (a ^ 5 + 10 * a ^ 3 * b ^ 2 + 10 * a ^ 2 * b ^ 3 + 10 * a * b ^ 4 + 3 * b ^ 5) +
    (c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5) = 0 →
    5 * b * (a ^ 4 + 2 * a ^ 3 * b + 4 * a ^ 2 * b ^ 2 + 3 * a * b ^ 3 + b ^ 4) +
    5 * d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4) = 0 →
    a + c = 0 ∧ b + d = 0 := by decide

lemma two_dvd_add_of_two_dvd_pow5_add {x y : R} (h : (2 : R) ∣ x ^ 5 + y ^ 5) :
    (2 : R) ∣ x + y := by
  rw [two_dvd_R_iff] at h ⊢
  have hx : x = ⟨x.re, x.im⟩ := (QuadraticAlgebra.mk_eta x).symm
  have hy : y = ⟨y.re, y.im⟩ := (QuadraticAlgebra.mk_eta y).symm
  have h1 : ((x ^ 5 + y ^ 5).re : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h.1
  have h2 : ((x ^ 5 + y ^ 5).im : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h.2
  rw [hx, hy, mk_pow5, mk_pow5] at h1 h2
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] at h1 h2
  push_cast at h1 h2
  obtain ⟨hac, hbd⟩ := zmod2_pow5_add_R _ _ _ _ h1 h2
  constructor
  · change ((2 : ℕ) : ℤ) ∣ (x + y).re
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, QuadraticAlgebra.re_add, Int.cast_add]
    exact hac
  · change ((2 : ℕ) : ℤ) ∣ (x + y).im
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, QuadraticAlgebra.im_add, Int.cast_add]
    exact hbd

lemma int_pow5_mod25 (n : ℤ) : (n : ZMod 25) ^ 5 = ((n % 5 : ℤ) : ZMod 25) ^ 5 := by
  set q := n / 5
  set r := n % 5
  have hdiv : n = 5 * q + r := (Int.mul_ediv_add_emod n 5).symm
  have hpoly : (5 * q + r) ^ 5 = r ^ 5 + 25 * (q * r ^ 4 + 10 * q ^ 2 * r ^ 3 +
      50 * q ^ 3 * r ^ 2 + 125 * q ^ 4 * r + 125 * q ^ 5) := by ring
  have h := congr_arg (Int.cast : ℤ → ZMod 25) (hdiv ▸ hpoly)
  push_cast at h
  have h25 : (25 : ZMod 25) = 0 := rfl
  rw [h25] at h
  simpa using h

lemma fin5_pow5_H1 : ∀ a b c : Fin 5, c ≠ 0 →
    ((a.val : ZMod 25) ^ 5 + (b.val : ZMod 25) ^ 5 = 2 * (c.val : ZMod 25) ^ 5) →
    a = b ∧ a ≠ 0 ∧ b ≠ 0 := by decide

lemma fin5_pow5_fermat : ∀ a b c : Fin 5, a ≠ 0 → b ≠ 0 → c ≠ 0 →
    (a.val : ZMod 25) ^ 5 + (b.val : ZMod 25) ^ 5 ≠ (c.val : ZMod 25) ^ 5 := by decide

lemma int_mod5_toFin5 (n : ℤ) :
    ∃ a : Fin 5, (a.val : ℤ) = n % 5 ∧ (a = 0 ↔ (5 : ℤ) ∣ n) := by
  have h0 : 0 ≤ n % 5 := Int.emod_nonneg n (by omega)
  have h5 : n % 5 < 5 := Int.emod_lt_of_pos n (by omega)
  refine ⟨⟨(n % 5).toNat, by omega⟩, by dsimp; omega, ?_⟩
  constructor
  · intro ha
    have hv : (n % 5).toNat = 0 := congr_arg Fin.val ha
    exact Int.dvd_of_emod_eq_zero (by omega)
  · intro hd
    have hrem : n % 5 = 0 := Int.emod_eq_zero_of_dvd hd
    ext; dsimp; omega

lemma mod25_H1_R {x y z : R} (hz : ¬ sqrt5 ∣ z) (heq : x ^ 5 + y ^ 5 = 2 * z ^ 5) :
    (5 : ℤ) ∣ (tr2 x - tr2 y) ∧ ¬ sqrt5 ∣ x ∧ ¬ sqrt5 ∣ y := by
  have htr : tr2 (x ^ 5) + tr2 (y ^ 5) = 2 * tr2 (z ^ 5) := by
    rw [← tr2_add, heq, tr2_two_mul]
  have h25 : (tr2 x : ZMod 25) ^ 5 + (tr2 y : ZMod 25) ^ 5 = 2 * (tr2 z : ZMod 25) ^ 5 := by
    rw [← tr2_pow5_mod25, ← tr2_pow5_mod25, ← tr2_pow5_mod25]
    have h := congr_arg (Int.cast : ℤ → ZMod 25) htr
    push_cast at h
    linear_combination 16 * h
  obtain ⟨ax, hax, hax0⟩ := int_mod5_toFin5 (tr2 x)
  obtain ⟨ay, hay, hay0⟩ := int_mod5_toFin5 (tr2 y)
  obtain ⟨az, haz, haz0⟩ := int_mod5_toFin5 (tr2 z)
  rw [int_pow5_mod25 (tr2 x), int_pow5_mod25 (tr2 y), int_pow5_mod25 (tr2 z),
    ← hax, ← hay, ← haz] at h25
  push_cast at h25
  have haz_ne : az ≠ 0 := fun h0 => hz ((sqrt5_dvd_iff z).mpr (haz0.mp h0))
  obtain ⟨hxy_eq, hax_ne, hay_ne⟩ := fin5_pow5_H1 ax ay az haz_ne h25
  refine ⟨?_, fun hx => hax_ne (hax0.mpr ((sqrt5_dvd_iff x).mp hx)),
    fun hy => hay_ne (hay0.mpr ((sqrt5_dvd_iff y).mp hy))⟩
  have hmod : tr2 x % 5 = tr2 y % 5 := by rw [← hax, ← hay, hxy_eq]
  exact Int.dvd_of_emod_eq_zero (by omega)

lemma no_fermat5_R {a b c : R} (ha : ¬ sqrt5 ∣ a) (hb : ¬ sqrt5 ∣ b) (hc : ¬ sqrt5 ∣ c) :
    a ^ 5 + b ^ 5 ≠ c ^ 5 := by
  intro heq
  have htr : tr2 (a ^ 5) + tr2 (b ^ 5) = tr2 (c ^ 5) := by rw [← tr2_add, heq]
  have h25 : (tr2 a : ZMod 25) ^ 5 + (tr2 b : ZMod 25) ^ 5 = (tr2 c : ZMod 25) ^ 5 := by
    rw [← tr2_pow5_mod25, ← tr2_pow5_mod25, ← tr2_pow5_mod25]
    have h := congr_arg (Int.cast : ℤ → ZMod 25) htr
    push_cast at h
    linear_combination 16 * h
  obtain ⟨xa, hxa, hxa0⟩ := int_mod5_toFin5 (tr2 a)
  obtain ⟨xb, hxb, hxb0⟩ := int_mod5_toFin5 (tr2 b)
  obtain ⟨xc, hxc, hxc0⟩ := int_mod5_toFin5 (tr2 c)
  rw [int_pow5_mod25 (tr2 a), int_pow5_mod25 (tr2 b), int_pow5_mod25 (tr2 c),
    ← hxa, ← hxb, ← hxc] at h25
  push_cast at h25
  exact fin5_pow5_fermat xa xb xc
    (fun h0 => ha ((sqrt5_dvd_iff a).mpr (hxa0.mp h0)))
    (fun h0 => hb ((sqrt5_dvd_iff b).mpr (hxb0.mp h0)))
    (fun h0 => hc ((sqrt5_dvd_iff c).mpr (hxc0.mp h0))) h25

lemma R_pow5_cong_int (τ : R) : ∃ C : ℤ, ∃ q : R, τ ^ 5 = (C : R) + 5 * q := by
  set c := τ.re
  set d := τ.im
  have hτ : τ = ⟨c, d⟩ := (QuadraticAlgebra.mk_eta τ).symm
  set C : ℤ := c ^ 5 + 10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 10 * c * d ^ 4 + 3 * d ^ 5
  set D : ℤ := d * (c ^ 4 + 2 * c ^ 3 * d + 4 * c ^ 2 * d ^ 2 + 3 * c * d ^ 3 + d ^ 4)
  refine ⟨C, ⟨0, D⟩, ?_⟩
  have hC : (C : R) = ⟨C, 0⟩ := by ext <;> simp
  rw [hτ, mk_pow5, hC]
  ext
  · simp; rfl
  · simp; dsimp [D]; ring

lemma not_five_dvd_of_pow5_cong_int {τ : R} {C : ℤ} {q : R}
    (hτ : ¬ sqrt5 ∣ τ) (h : τ ^ 5 = (C : R) + 5 * q) : ¬ (5 : ℤ) ∣ C := by
  intro h5C
  have h5_tr : (5 : ℤ) ∣ tr2 (τ ^ 5) := by
    rw [h, tr2_add, tr2_intCast]
    obtain ⟨k, hk⟩ := h5C
    refine ⟨2 * k + tr2 q, ?_⟩
    have hq : tr2 (5 * q) = 5 * tr2 q := by simp [tr2]; ring
    rw [hq, hk]; ring
  have h5_τ : sqrt5 ∣ τ ^ 5 := (sqrt5_dvd_iff _).mpr h5_tr
  exact hτ (prime_sqrt5.dvd_of_dvd_pow h5_τ)

lemma five_dvd_R_iff (a : R) : (5 : R) ∣ a ↔ (5 : ℤ) ∣ a.re ∧ (5 : ℤ) ∣ a.im := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.re, by simp⟩, ⟨q.im, by simp⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
    refine ⟨⟨r, i⟩, ?_⟩
    ext <;> simp [hr, hi]

lemma zmod5_om_pow_inj : ∀ e1 e2 : Fin 5, ∀ c1 c2 : ZMod 5, c1 ≠ 0 → c2 ≠ 0 →
    let v : Fin 5 → ZMod 5 × ZMod 5 := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩]
    c1 * (v e1).1 = c2 * (v e2).1 → c1 * (v e1).2 = c2 * (v e2).2 → e1 = e2 := by decide

lemma om_pow_mod5_inj {c1 c2 : ℤ} {e1 e2 : ℕ}
    (hc1 : ¬ (5 : ℤ) ∣ c1) (hc2 : ¬ (5 : ℤ) ∣ c2)
    (he1 : e1 ∈ Finset.range 5) (he2 : e2 ∈ Finset.range 5)
    (h : (5 : R) ∣ (c1 : R) * ω₀ ^ e1 - (c2 : R) * ω₀ ^ e2) : e1 = e2 := by
  rw [five_dvd_R_iff] at h
  have hre : (((c1 : R) * ω₀ ^ e1).re : ZMod 5) = (((c2 : R) * ω₀ ^ e2).re : ZMod 5) := by
    have h0 : ((((c1 : R) * ω₀ ^ e1 - (c2 : R) * ω₀ ^ e2).re : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h.1
    simp only [QuadraticAlgebra.re_sub, Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  have him : (((c1 : R) * ω₀ ^ e1).im : ZMod 5) = (((c2 : R) * ω₀ ^ e2).im : ZMod 5) := by
    have h0 : ((((c1 : R) * ω₀ ^ e1 - (c2 : R) * ω₀ ^ e2).im : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h.2
    simp only [QuadraticAlgebra.im_sub, Int.cast_sub] at h0
    exact sub_eq_zero.mp h0
  rw [Finset.mem_range] at he1 he2
  have hv : ∀ k : Fin 5, ((ω₀ ^ k.val).re : ZMod 5) =
      (![(⟨1, 0⟩ : ZMod 5 × ZMod 5), ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩] k).1 ∧
      ((ω₀ ^ k.val).im : ZMod 5) =
      (![(⟨1, 0⟩ : ZMod 5 × ZMod 5), ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩] k).2 := by
    intro k
    fin_cases k <;> simp [ω₀, pow_succ, pow_zero]
  have hmul_re : ∀ (c : ℤ) (x : R), ((c : R) * x).re = c * x.re := fun c x => by simp
  have hmul_im : ∀ (c : ℤ) (x : R), ((c : R) * x).im = c * x.im := fun c x => by simp
  rw [hmul_re, hmul_re] at hre
  rw [hmul_im, hmul_im] at him
  push_cast at hre him
  let f1 : Fin 5 := ⟨e1, he1⟩
  let f2 : Fin 5 := ⟨e2, he2⟩
  have h1 := hv f1
  have h2 := hv f2
  dsimp only [f1, f2] at h1 h2
  rw [h1.1, h2.1] at hre
  rw [h1.2, h2.2] at him
  have hc1' : (c1 : ZMod 5) ≠ 0 := by
    intro hc; exact hc1 ((ZMod.intCast_zmod_eq_zero_iff_dvd c1 5).mp hc)
  have hc2' : (c2 : ZMod 5) ≠ 0 := by
    intro hc; exact hc2 ((ZMod.intCast_zmod_eq_zero_iff_dvd c2 5).mp hc)
  exact congr_arg Fin.val (zmod5_om_pow_inj f1 f2 (c1 : ZMod 5) (c2 : ZMod 5) hc1' hc2' hre him)

lemma pow5_unit_of_coprime_R {a b c : R} (hcop : IsCoprime a b) (heq : a * b = c ^ 5) :
    ∃ e ∈ Finset.range 5, ∃ τ : R, a = ω₀ ^ e * τ ^ 5 := by
  obtain ⟨γ0, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow' hcop heq
  obtain ⟨e, he, η, -, hη⟩ := unit_form (u0 : R) u0.isUnit
  exact ⟨e, he, γ0 * η, by rw [← hu0, hη]; ring⟩

/- ## Section 5: Embedding `R ↪ 𝓞 K5` and Cyclotomic Unit/Shift Lemmas -/

noncomputable def emb : R →+* 𝓞 K5 where
  toFun x := (x.re : 𝓞 K5) - (x.im : 𝓞 K5) * ζ ^ 2 - (x.im : 𝓞 K5) * ζ ^ 3
  map_one' := by simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    ring_nf
    simp only [ζ6, ζ5, ζ4]
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

lemma emb_def (x : R) :
    emb x = (x.re : 𝓞 K5) - (x.im : 𝓞 K5) * ζ ^ 2 - (x.im : 𝓞 K5) * ζ ^ 3 := rfl

lemma emb_ω₀ : emb ω₀ = -(ζ ^ 2 + ζ ^ 3) := by
  simp [emb_def, ω₀]; ring

lemma emb_ω_inv : emb ω_inv = ζ + ζ ^ 4 := by
  simp [emb_def, ω_inv, ζ4]; ring

lemma emb_injective : Function.Injective emb := by
  intro x y h
  have hc : (x.re : 𝓞 K5) + (0 : ℤ) * ζ + (-x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
      (y.re : 𝓞 K5) + (0 : ℤ) * ζ + (-y.im : ℤ) * ζ ^ 2 + (-y.im : ℤ) * ζ ^ 3 := by
    simp only [emb_def] at h
    push_cast
    linear_combination h
  obtain ⟨hre, -, him, -⟩ := coord5_eq hc
  ext <;> omega

lemma conj5_emb (x : R) : conj5 (emb x) = emb x := by
  simp only [emb_def, map_sub, map_mul, map_pow, map_intCast, conj5_ζ]
  have h8 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by
    calc (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 := by ring
      _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
  have h12 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by
    calc (ζ ^ 4) ^ 3 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
      _ = ζ ^ 2 := by rw [ζ_pow5]; ring
  rw [h8, h12]; ring

lemma exists_emb_of_conj5_eq {w : 𝓞 K5} (h : conj5 w = w) : ∃ x : R, emb x = w := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 w
  have hconj : conj5 ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
      ((b0 - b1 : ℤ) : 𝓞 K5) + (-b1 : ℤ) * ζ + (b3 - b1 : ℤ) * ζ ^ 2 + (b2 - b1 : ℤ) * ζ ^ 3 := by
    simp only [map_add, map_mul, map_pow, map_intCast, conj5_ζ]
    have h8 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by
      calc (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 := by ring
        _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
    have h12 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by
      calc (ζ ^ 4) ^ 3 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
        _ = ζ ^ 2 := by rw [ζ_pow5]; ring
    rw [h8, h12, ζ4]; push_cast; ring
  rw [hconj] at h
  obtain ⟨-, h1, h2, -⟩ := coord5_eq h
  have hb1 : b1 = 0 := by omega
  have hb23 : b2 = b3 := by omega
  refine ⟨⟨b0, -b2⟩, ?_⟩
  simp only [emb_def, hb1, hb23]
  push_cast
  ring

lemma isUnit_of_emb_isUnit {x : R} (hx : IsUnit (emb x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  set v : 𝓞 K5 := ((u⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5)
  have hxv : emb x * v = 1 := by rw [← hu]; exact Units.mul_inv u
  have hcv : conj5 v = v := by
    have h1 : emb x * conj5 v = 1 := by
      have := congr_arg conj5 hxv
      rw [map_mul, map_one, conj5_emb] at this
      exact this
    calc conj5 v = (v * emb x) * conj5 v := by rw [mul_comm v, hxv, one_mul]
      _ = v * (emb x * conj5 v) := by ring
      _ = v := by rw [h1, mul_one]
  obtain ⟨y, hy⟩ := exists_emb_of_conj5_eq hcv
  have hxy : x * y = 1 := emb_injective (by rw [map_mul, map_one, hy, hxv])
  exact ⟨⟨x, y, hxy, mul_comm x y ▸ hxy⟩, rfl⟩

lemma isCoprime_of_emb_isCoprime {x y : R} (h : IsCoprime (emb x) (emb y)) : IsCoprime x y := by
  set g := EuclideanDomain.gcd x y
  have hgx : emb g ∣ emb x := map_dvd emb (EuclideanDomain.gcd_dvd_left x y)
  have hgy : emb g ∣ emb y := map_dvd emb (EuclideanDomain.gcd_dvd_right x y)
  have hgu : IsUnit g := isUnit_of_emb_isUnit (h.isUnit_of_dvd' hgx hgy)
  obtain ⟨u, hu⟩ := hgu
  have hab : g = x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y :=
    EuclideanDomain.gcd_eq_gcd_ab x y
  refine ⟨(u⁻¹ : Rˣ) * EuclideanDomain.gcdA x y, (u⁻¹ : Rˣ) * EuclideanDomain.gcdB x y, ?_⟩
  calc ((u⁻¹ : Rˣ) : R) * EuclideanDomain.gcdA x y * x +
        ((u⁻¹ : Rˣ) : R) * EuclideanDomain.gcdB x y * y
      = ((u⁻¹ : Rˣ) : R) * (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
    _ = ((u⁻¹ : Rˣ) : R) * g := by rw [← hab]
    _ = ((u⁻¹ : Rˣ) : R) * (u : R) := by rw [hu]
    _ = 1 := Units.inv_mul u

lemma five_dvd_of_emb_five_dvd {x : R} (h : (5 : 𝓞 K5) ∣ emb x) : (5 : R) ∣ x := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 q
  have hc : (x.re : 𝓞 K5) + (0 : ℤ) * ζ + (-x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
      ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
    simp only [emb_def] at hq
    push_cast
    linear_combination hq
  obtain ⟨hre, -, him, -⟩ := coord5_eq hc
  rw [five_dvd_R_iff]
  exact ⟨⟨b0, hre⟩, ⟨-b2, by omega⟩⟩

lemma prod_234_zeta :
    (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) =
      (4 : ℤ) + (3 : ℤ) * ζ + (2 : ℤ) * ζ ^ 2 + (1 : ℤ) * ζ ^ 3 := by
  push_cast
  ring_nf
  simp only [ζ9, ζ7, ζ6, ζ5, ζ4]
  ring

lemma not_lam_dvd_int {k : ℤ} (hk : ¬ (5 : ℤ) ∣ k) : ¬ (1 - ζ) ∣ (k : 𝓞 K5) := by
  rintro ⟨q, hq⟩
  have h5 : (5 : 𝓞 K5) ∣ (k : 𝓞 K5) * ((1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4)) := by
    refine ⟨q, ?_⟩
    calc (k : 𝓞 K5) * ((1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4))
        = (1 - ζ) * q * ((1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4)) := by rw [hq]
      _ = ((1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4)) * q := by ring
      _ = 5 * q := by rw [five_eq_prod_zeta]
  obtain ⟨w, hw⟩ := h5
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 w
  rw [prod_234_zeta] at hw
  have hc : ((4 * k : ℤ) : 𝓞 K5) + (3 * k : ℤ) * ζ + (2 * k : ℤ) * ζ ^ 2 + (k : ℤ) * ζ ^ 3 =
      ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
    push_cast
    linear_combination hw
  obtain ⟨-, -, -, h3⟩ := coord5_eq hc
  exact hk ⟨b3, h3⟩

lemma lam_dvd_sub_conj5 (w : 𝓞 K5) : (1 - ζ) ∣ (w - conj5 w) := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 w
  have hconj : conj5 ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
      (b0 : 𝓞 K5) + b1 * ζ ^ 4 + b2 * ζ ^ 3 + b3 * ζ ^ 2 := by
    simp only [map_add, map_mul, map_pow, map_intCast, conj5_ζ]
    have h8 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by
      calc (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 := by ring
        _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
    have h12 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by
      calc (ζ ^ 4) ^ 3 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
        _ = ζ ^ 2 := by rw [ζ_pow5]; ring
    rw [h8, h12]
  rw [hconj]
  refine ⟨b1 * (ζ + ζ ^ 2 + ζ ^ 3) + (b2 - b3) * ζ ^ 2, ?_⟩
  ring_nf

lemma lam_dvd_one_sub_pow (k : ℕ) : (1 - ζ) ∣ (1 - ζ ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + ζ ^ k, ?_⟩
    calc 1 - ζ ^ (k + 1) = (1 - ζ ^ k) + (1 - ζ) * ζ ^ k := by ring
      _ = (1 - ζ) * q + (1 - ζ) * ζ ^ k := by rw [hq]
      _ = (1 - ζ) * (q + ζ ^ k) := by ring

lemma unit_structure_K5 {u : 𝓞 K5} (hu : IsUnit u) :
    ∃ m ∈ Finset.range 5, ∃ v : R, IsUnit v ∧ u = ζ ^ m * emb v := by
  obtain ⟨u0, rfl⟩ := hu
  set u0_bar : (𝓞 K5)ˣ := Units.map conj5.toMonoidHom u0
  set η_u : (𝓞 K5)ˣ := u0 * u0_bar⁻¹
  have hη_norm : (η_u : 𝓞 K5) * conj5 (η_u : 𝓞 K5) = 1 := by
    have hub : (u0_bar : 𝓞 K5) = conj5 (u0 : 𝓞 K5) := rfl
    have hinv1 : (u0_bar : 𝓞 K5) * ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5) = 1 := Units.mul_inv u0_bar
    have hinv2 : (u0 : 𝓞 K5) * conj5 ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5) = 1 := by
      have := congr_arg conj5 hinv1
      rw [map_mul, map_one, hub, conj5_involution] at this
      exact this
    have hη_val : (η_u : 𝓞 K5) = (u0 : 𝓞 K5) * ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5) := rfl
    rw [hη_val, map_mul]
    calc (u0 : 𝓞 K5) * ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5) *
          (conj5 (u0 : 𝓞 K5) * conj5 ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5))
        = ((u0 : 𝓞 K5) * conj5 ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5)) *
          ((u0_bar : 𝓞 K5) * ((u0_bar⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5)) := by rw [hub]; ring
      _ = 1 := by rw [hinv2, hinv1, mul_one]
  obtain ⟨s, hs, k, hk, hη_eq⟩ := kronecker_unit5 hη_norm
  have hu0_rel : (u0 : 𝓞 K5) = s * ζ ^ k * conj5 (u0 : 𝓞 K5) := by
    have hub : (u0_bar : 𝓞 K5) = conj5 (u0 : 𝓞 K5) := rfl
    have hu_eq : η_u * u0_bar = u0 := by simp [η_u]
    calc (u0 : 𝓞 K5) = ((η_u * u0_bar : (𝓞 K5)ˣ) : 𝓞 K5) := (congr_arg Units.val hu_eq).symm
      _ = (η_u : 𝓞 K5) * (u0_bar : 𝓞 K5) := Units.val_mul η_u u0_bar
      _ = s * ζ ^ k * conj5 (u0 : 𝓞 K5) := by rw [hη_eq, hub]
  have hs1 : s = 1 := by
    rcases hs with rfl | rfl
    · rfl
    · exfalso
      have hlam_2u : (1 - ζ) ∣ (2 : 𝓞 K5) * (u0 : 𝓞 K5) := by
        have h1 : (1 - ζ) ∣ ((u0 : 𝓞 K5) - conj5 (u0 : 𝓞 K5)) := lam_dvd_sub_conj5 (u0 : 𝓞 K5)
        have h2 : (1 - ζ) ∣ (1 - ζ ^ k) * conj5 (u0 : 𝓞 K5) :=
          dvd_mul_of_dvd_left (lam_dvd_one_sub_pow k) _
        have hsum : (2 : 𝓞 K5) * (u0 : 𝓞 K5) =
            ((u0 : 𝓞 K5) - conj5 (u0 : 𝓞 K5)) + (1 - ζ ^ k) * conj5 (u0 : 𝓞 K5) := by
          linear_combination hu0_rel
        rw [hsum]
        exact dvd_add h1 h2
      have hlam_2 : (1 - ζ) ∣ ((2 : ℤ) : 𝓞 K5) := by
        obtain ⟨q, hq⟩ := hlam_2u
        refine ⟨q * ((u0⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5), ?_⟩
        calc ((2 : ℤ) : 𝓞 K5) = (2 : 𝓞 K5) * ((u0 : 𝓞 K5) * ((u0⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5)) := by
              rw [Units.mul_inv]; push_cast; ring
          _ = ((2 : 𝓞 K5) * (u0 : 𝓞 K5)) * ((u0⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5) := by ring
          _ = (1 - ζ) * (q * ((u0⁻¹ : (𝓞 K5)ˣ) : 𝓞 K5)) := by rw [hq]; ring
      exact not_lam_dvd_int (k := 2) (by norm_num) hlam_2
  subst hs1
  simp only [one_mul] at hu0_rel
  set m := (3 * k) % 5
  have hm : m ∈ Finset.range 5 := Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
  set w : 𝓞 K5 := ζ ^ (5 - m) * (u0 : 𝓞 K5)
  have hw_conj : conj5 w = w := by
    rw [Finset.mem_range] at hk
    have hpow : ζ ^ (4 * (5 - m)) = ζ ^ m := by
      have hm5 : m < 5 := Nat.mod_lt _ (by norm_num)
      interval_cases m <;>
        (try simp only [pow_zero]) <;>
        (ring_nf; simp only [show ζ ^ 20 = (ζ ^ 5) ^ 4 by ring,
          show ζ ^ 16 = (ζ ^ 5) ^ 3 * ζ by ring,
          show ζ ^ 12 = (ζ ^ 5) ^ 2 * ζ ^ 2 by ring,
          show ζ ^ 8 = ζ ^ 5 * ζ ^ 3 by ring, ζ_pow5]; ring)
    have hmk : ζ ^ (m + (5 - k)) = ζ ^ (5 - m) := by
      have hmod : (m + (5 - k)) % 5 = (5 - m) % 5 := by
        dsimp [m]; interval_cases k <;> omega
      have hzeta_mod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % 5) := fun a => by
        conv_lhs => rw [← Nat.div_add_mod a 5, pow_add, pow_mul, ζ_pow5, one_pow, one_mul]
      rw [hzeta_mod (m + (5 - k)), hzeta_mod (5 - m), hmod]
    have hconj_u0 : conj5 (u0 : 𝓞 K5) = ζ ^ (5 - k) * (u0 : 𝓞 K5) := by
      calc conj5 (u0 : 𝓞 K5) = ζ ^ 5 * conj5 (u0 : 𝓞 K5) := by rw [ζ_pow5, one_mul]
        _ = ζ ^ (5 - k) * (ζ ^ k * conj5 (u0 : 𝓞 K5)) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
        _ = ζ ^ (5 - k) * (u0 : 𝓞 K5) := by rw [← hu0_rel]
    calc conj5 w = (ζ ^ 4) ^ (5 - m) * conj5 (u0 : 𝓞 K5) := by
          dsimp [w]; simp only [map_mul, map_pow, conj5_ζ]
      _ = ζ ^ (4 * (5 - m)) * conj5 (u0 : 𝓞 K5) := by rw [← pow_mul]
      _ = ζ ^ m * (ζ ^ (5 - k) * (u0 : 𝓞 K5)) := by rw [hpow, hconj_u0]
      _ = ζ ^ (m + (5 - k)) * (u0 : 𝓞 K5) := by rw [← mul_assoc, ← pow_add]
      _ = w := by rw [hmk]
  obtain ⟨v, hv⟩ := exists_emb_of_conj5_eq hw_conj
  have hζ_unit : IsUnit (ζ ^ (5 - m)) := by
    refine ⟨⟨ζ ^ (5 - m), ζ ^ m, ?_, ?_⟩, rfl⟩
    · rw [← pow_add, Nat.sub_add_cancel (by omega), ζ_pow5]
    · rw [← pow_add, Nat.add_sub_cancel' (by omega), ζ_pow5]
  have hv_unit : IsUnit v := isUnit_of_emb_isUnit (hv.symm ▸ hζ_unit.mul u0.isUnit)
  refine ⟨m, hm, v, hv_unit, ?_⟩
  calc (u0 : 𝓞 K5) = ζ ^ 5 * (u0 : 𝓞 K5) := by rw [ζ_pow5, one_mul]
    _ = ζ ^ m * (ζ ^ (5 - m) * (u0 : 𝓞 K5)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
    _ = ζ ^ m * emb v := by dsimp [w] at hv; rw [← hv]

lemma unit_form_K5 {u : 𝓞 K5} (hu : IsUnit u) :
    ∃ m ∈ Finset.range 5, ∃ r ∈ Finset.range 5, ∃ η : R,
      u = ζ ^ m * emb (ω₀ ^ r) * (emb η) ^ 5 := by
  obtain ⟨m, hm, v, hv, rfl⟩ := unit_structure_K5 hu
  obtain ⟨r, hr, η, -, rfl⟩ := unit_form v hv
  exact ⟨m, hm, r, hr, η, by rw [map_mul, map_pow (f := emb) η 5]; ring⟩

lemma pow5_add_pow5_fac (X Y : 𝓞 K5) :
    X ^ 5 + Y ^ 5 =
      (X + Y) * (X + ζ * Y) * (X + ζ ^ 2 * Y) * (X + ζ ^ 3 * Y) * (X + ζ ^ 4 * Y) := by
  ring_nf
  simp only [ζ10, ζ9, ζ8, ζ7, ζ6, ζ5, ζ4]
  ring

lemma isCoprime_of_isUnit_left {α : Type*} [CommRing α] {u a : α} (hu : IsUnit u) :
    IsCoprime u a := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  exact ⟨v, 0, by simp [hv]⟩

lemma isCoprime_of_isUnit_right {α : Type*} [CommRing α] {a u : α} (hu : IsUnit u) :
    IsCoprime a u := (isCoprime_of_isUnit_left hu).symm

lemma isCoprime_add_mul {A B u : 𝓞 K5} (hAB : IsCoprime A B)
    (h5 : IsCoprime (A + B) (5 : 𝓞 K5)) (hu : (1 - u) ∣ (5 : 𝓞 K5)) :
    IsCoprime (A + B) (A + u * B) := by
  obtain ⟨a, b, hab⟩ := hAB
  obtain ⟨x, y, hxy⟩ := h5
  obtain ⟨d, hd⟩ := hu
  refine ⟨x - y * d * (a * u - b), -y * d * (b - a), ?_⟩
  have hlin : (a * u - b) * (A + B) + (b - a) * (A + u * B) = -(1 - u) * (a * A + b * B) := by
    ring
  rw [hab, mul_one] at hlin
  calc (x - y * d * (a * u - b)) * (A + B) + (-y * d * (b - a)) * (A + u * B)
      = x * (A + B) - y * d * ((a * u - b) * (A + B) + (b - a) * (A + u * B)) := by ring
    _ = x * (A + B) + y * ((1 - u) * d) := by rw [hlin]; ring
    _ = x * (A + B) + y * 5 := by rw [← hd]
    _ = 1 := hxy

lemma isUnit_zeta_pow (k : ℕ) : IsUnit (ζ ^ k) := by
  have hz : IsUnit ζ := ⟨⟨ζ, ζ ^ 4, by rw [← pow_succ', ζ_pow5], by rw [← pow_succ, ζ_pow5]⟩, rfl⟩
  exact hz.pow k

lemma isCoprime_add_zeta_pows {A B : 𝓞 K5} (hAB : IsCoprime A B)
    {i j : ℕ} (hi : i < 5) (hj : j < 5) (hij : i ≠ j)
    (h5 : IsCoprime (A + ζ ^ i * B) (5 : 𝓞 K5)) :
    IsCoprime (A + ζ ^ i * B) (A + ζ ^ j * B) := by
  set d := (j + 5 - i) % 5
  have hd_pos : 1 ≤ d ∧ d < 5 := by
    dsimp [d]; omega
  have hzeta_d : ζ ^ i * ζ ^ d = ζ ^ j := by
    have hmod : (i + d) % 5 = j := by dsimp [d]; omega
    have hzeta_mod : ∀ a : ℕ, ζ ^ a = ζ ^ (a % 5) := fun a => by
      conv_lhs => rw [← Nat.div_add_mod a 5, pow_add, pow_mul, ζ_pow5, one_pow, one_mul]
    rw [← pow_add, hzeta_mod (i + d), hmod]
  have hdvd5 : (1 - ζ ^ d) ∣ (5 : 𝓞 K5) := by
    obtain ⟨hd1, hd5⟩ := hd_pos
    interval_cases d
    · exact ⟨(1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4), by rw [← five_eq_prod_zeta]; ring⟩
    · exact ⟨(1 - ζ) * (1 - ζ ^ 3) * (1 - ζ ^ 4), by rw [← five_eq_prod_zeta]; ring⟩
    · exact ⟨(1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 4), by rw [← five_eq_prod_zeta]; ring⟩
    · exact ⟨(1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3), by rw [← five_eq_prod_zeta]; ring⟩
  have hAB' : IsCoprime A (ζ ^ i * B) :=
    (isCoprime_of_isUnit_right (isUnit_zeta_pow i)).mul_right hAB
  have h := isCoprime_add_mul hAB' h5 hdvd5
  have he : A + ζ ^ d * (ζ ^ i * B) = A + ζ ^ j * B := by
    rw [← mul_assoc, mul_comm (ζ ^ d), hzeta_d]
  rwa [he] at h

lemma lam_diff_mod5 (b0 b1 b2 b3 : ℤ) :
    (1 - ζ) * (((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) -
      conj5 ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3)) =
    ((b1 + 2 * b2 + 3 * b3 : ℤ) : 𝓞 K5) * (2 + 2 * ζ + ζ ^ 3) +
      5 * (((-b2 - b3 : ℤ) : 𝓞 K5) * (1 + ζ) - (b2 : 𝓞 K5) * ζ ^ 3) := by
  have hconj : conj5 ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
      (b0 : 𝓞 K5) + b1 * ζ ^ 4 + b2 * ζ ^ 3 + b3 * ζ ^ 2 := by
    simp only [map_add, map_mul, map_pow, map_intCast, conj5_ζ]
    have h8 : (ζ ^ 4) ^ 2 = ζ ^ 3 := by
      calc (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 := by ring
        _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
    have h12 : (ζ ^ 4) ^ 3 = ζ ^ 2 := by
      calc (ζ ^ 4) ^ 3 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
        _ = ζ ^ 2 := by rw [ζ_pow5]; ring
    rw [h8, h12]
  rw [hconj]
  push_cast
  ring_nf
  simp only [ζ5, ζ4]
  ring

lemma exists_shift_five_dvd_lam_diff {α : 𝓞 K5} (h5 : IsCoprime α (5 : 𝓞 K5)) :
    ∃ j ∈ Finset.range 5, (5 : 𝓞 K5) ∣ (1 - ζ) * (ζ ^ j * α - conj5 (ζ ^ j * α)) := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 α
  have hS0 : ¬ (5 : ℤ) ∣ (b0 + b1 + b2 + b3) := by
    rintro ⟨k, hk⟩
    have hlam_α : (1 - ζ) ∣ ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) := by
      have h1 : (1 - ζ) ∣ ((b0 + b1 + b2 + b3 : ℤ) : 𝓞 K5) := by
        rw [hk]; push_cast
        have h5l : (1 - ζ) ∣ (5 : 𝓞 K5) :=
          ⟨(1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4), by rw [← five_eq_prod_zeta]; ring⟩
        exact dvd_mul_of_dvd_left h5l _
      have h2 : ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
          ((b0 + b1 + b2 + b3 : ℤ) : 𝓞 K5) -
            (1 - ζ) * (b1 + b2 * (1 + ζ) + b3 * (1 + ζ + ζ ^ 2)) := by
        push_cast; ring
      rw [h2]
      exact dvd_sub h1 (dvd_mul_right _ _)
    have hlam_5 : (1 - ζ) ∣ (5 : 𝓞 K5) :=
      ⟨(1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4), by rw [← five_eq_prod_zeta]; ring⟩
    have hlam_1 : (1 - ζ) ∣ ((1 : ℤ) : 𝓞 K5) := by
      have hu := h5.isUnit_of_dvd' hlam_α hlam_5
      simpa using hu.dvd
    exact not_lam_dvd_int (k := 1) (by norm_num) hlam_1
  set S0 := b0 + b1 + b2 + b3
  set S1 := b1 + 2 * b2 + 3 * b3
  have hex : ∃ j : ℕ, j < 5 ∧ (5 : ℤ) ∣ (j * S0 + S1) := by
    have hS0z : (S0 : ZMod 5) ≠ 0 := fun h => hS0 ((ZMod.intCast_zmod_eq_zero_iff_dvd S0 5).mp h)
    set r : ZMod 5 := -(S1 : ZMod 5) * (S0 : ZMod 5)⁻¹
    refine ⟨r.val, r.val_lt, ?_⟩
    change ((5 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [r]
    rw [mul_assoc, inv_mul_cancel₀ hS0z, mul_one, neg_add_cancel]
  obtain ⟨j, hj5, hjdvd⟩ := hex
  refine ⟨j, Finset.mem_range.mpr hj5, ?_⟩
  have hstep : ∀ c0 c1 c2 c3 : ℤ,
      ζ * ((c0 : 𝓞 K5) + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3) =
        ((-c3 : ℤ) : 𝓞 K5) + (c0 - c3 : ℤ) * ζ + (c1 - c3 : ℤ) * ζ ^ 2 + (c2 - c3 : ℤ) * ζ ^ 3 := by
    intro c0 c1 c2 c3; push_cast; linear_combination (c3 : 𝓞 K5) * ζ_cyc
  have hiter : ∀ k : ℕ, ∃ c0 c1 c2 c3 : ℤ,
      ζ ^ k * ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
        (c0 : 𝓞 K5) + c1 * ζ + c2 * ζ ^ 2 + c3 * ζ ^ 3 ∧
      (5 : ℤ) ∣ ((c0 + c1 + c2 + c3) - S0) ∧
      (5 : ℤ) ∣ ((c1 + 2 * c2 + 3 * c3) - (k * S0 + S1)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨b0, b1, b2, b3, by simp, ⟨0, by dsimp [S0]; ring⟩, ⟨0, by dsimp [S1]; ring⟩⟩
    | succ k ih =>
      obtain ⟨c0, c1, c2, c3, heq, h0, h1⟩ := ih
      refine ⟨-c3, c0 - c3, c1 - c3, c2 - c3, ?_, ?_, ?_⟩
      · rw [pow_succ', mul_assoc, heq, hstep]
      · obtain ⟨q0, hq0⟩ := h0
        exact ⟨q0 - c3, by omega⟩
      · obtain ⟨q0, hq0⟩ := h0
        obtain ⟨q1, hq1⟩ := h1
        refine ⟨q0 + q1 - 2 * c3, ?_⟩
        push_cast
        linarith
  obtain ⟨c0, c1, c2, c3, heq, -, h1⟩ := hiter j
  rw [heq, lam_diff_mod5]
  have h5c : (5 : ℤ) ∣ (c1 + 2 * c2 + 3 * c3) := by
    obtain ⟨q1, hq1⟩ := h1
    obtain ⟨q2, hq2⟩ := hjdvd
    exact ⟨q1 + q2, by linarith⟩
  obtain ⟨m, hm⟩ := h5c
  rw [hm]
  refine ⟨(m : 𝓞 K5) * (2 + 2 * ζ + ζ ^ 3) +
    (((-c2 - c3 : ℤ) : 𝓞 K5) * (1 + ζ) - (c2 : 𝓞 K5) * ζ ^ 3), ?_⟩
  push_cast
  ring

lemma unit_fixed_of_five_dvd_lam_diff {α : 𝓞 K5} (hu : IsUnit α)
    (h5 : (5 : 𝓞 K5) ∣ (1 - ζ) * (α - conj5 α)) : conj5 α = α := by
  obtain ⟨m, hm, v, hv, rfl⟩ := unit_structure_K5 hu
  have h5_m : (5 : 𝓞 K5) ∣ (1 - ζ) * (ζ ^ m - conj5 (ζ ^ m)) := by
    obtain ⟨u, hu_eq⟩ := hv
    have hemb_inv : emb (u⁻¹ : Rˣ) * emb v = 1 := by
      rw [← hu_eq, ← map_mul, Units.inv_mul, map_one]
    obtain ⟨q, hq⟩ := h5
    refine ⟨emb (u⁻¹ : Rˣ) * q, ?_⟩
    have hconj_eq : conj5 (ζ ^ m * emb v) = conj5 (ζ ^ m) * emb v := by
      rw [map_mul, conj5_emb]
    calc (1 - ζ) * (ζ ^ m - conj5 (ζ ^ m))
        = (1 - ζ) * (ζ ^ m - conj5 (ζ ^ m)) * (emb (u⁻¹ : Rˣ) * emb v) := by rw [hemb_inv, mul_one]
      _ = emb (u⁻¹ : Rˣ) * ((1 - ζ) * (ζ ^ m * emb v - conj5 (ζ ^ m * emb v))) := by
          rw [hconj_eq]; ring
      _ = 5 * (emb (u⁻¹ : Rˣ) * q) := by rw [hq]; ring
  rw [Finset.mem_range] at hm
  have hm0 : m = 0 := by
    obtain ⟨q, hq⟩ := h5_m
    obtain ⟨b0, b1, b2, b3, rfl⟩ := exists_coord5 q
    have h5q : 5 * ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) =
        ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
      push_cast; ring
    rw [h5q] at hq
    interval_cases m
    · rfl
    · exfalso
      have hc : ((2 : ℤ) : 𝓞 K5) + (2 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (1 : ℤ) * ζ ^ 3 =
          ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
        simp only [pow_one, conj5_ζ] at hq
        rw [← hq]; push_cast; ring_nf; simp only [ζ5, ζ4]; ring
      obtain ⟨h0, -, -, -⟩ := coord5_eq hc; omega
    · exfalso
      have hc : ((-1 : ℤ) : 𝓞 K5) + (-1 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (-3 : ℤ) * ζ ^ 3 =
          ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
        have hc2 : conj5 (ζ ^ 2) = ζ ^ 3 := by
          rw [map_pow, conj5_ζ, ← pow_mul]
          calc ζ ^ 8 = ζ ^ 5 * ζ ^ 3 := by ring
            _ = ζ ^ 3 := by rw [ζ_pow5, one_mul]
        rw [hc2] at hq
        rw [← hq]; push_cast; ring_nf; simp only [ζ4]; ring
      obtain ⟨h0, -, -, -⟩ := coord5_eq hc; omega
    · exfalso
      have hc : ((1 : ℤ) : 𝓞 K5) + (1 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (3 : ℤ) * ζ ^ 3 =
          ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
        have hc3 : conj5 (ζ ^ 3) = ζ ^ 2 := by
          rw [map_pow, conj5_ζ, ← pow_mul]
          calc ζ ^ 12 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
            _ = ζ ^ 2 := by rw [ζ_pow5]; ring
        rw [hc3] at hq
        rw [← hq]; push_cast; ring_nf; simp only [ζ4]; ring
      obtain ⟨h0, -, -, -⟩ := coord5_eq hc; omega
    · exfalso
      have hc : ((-2 : ℤ) : 𝓞 K5) + (-2 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (-1 : ℤ) * ζ ^ 3 =
          ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ + (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
        have hc4 : conj5 (ζ ^ 4) = ζ := by
          rw [map_pow, conj5_ζ, ← pow_mul]
          calc ζ ^ 16 = (ζ ^ 5) ^ 3 * ζ := by ring
            _ = ζ := by rw [ζ_pow5]; ring
        rw [hc4] at hq
        rw [← hq]; push_cast; ring_nf; simp only [ζ5, ζ4]; ring
      obtain ⟨h0, -, -, -⟩ := coord5_eq hc; omega
  subst hm0
  simp [conj5_emb]

/- ## Section 6: Infinite Descent in `R = ℤ[(1 + √5)/2]` for `x ^ 5 + y ^ 5 = 2 * z ^ 5` (`√5 ∤ z`) -/

lemma one_add_zeta_eq : (1 : 𝓞 K5) + ζ = -ζ ^ 3 * emb ω₀ := by
  rw [emb_ω₀]
  ring_nf
  simp only [ζ6, ζ5]

lemma zeta3_eq_neg_one_add_zeta : ζ ^ 3 = -(1 + ζ) * emb ω_inv := by
  have h : (1 + ζ) * emb ω_inv = -ζ ^ 3 * emb (ω₀ * ω_inv) := by
    rw [map_mul, one_add_zeta_eq]; ring
  rw [ω₀_mul_inv, map_one, mul_one] at h
  linear_combination h

lemma emb_add_zeta_mul (x y : R) :
    emb x + ζ * emb y =
      ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
      (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 := by
  simp only [emb_def]
  push_cast
  ring_nf
  simp only [ζ4]
  ring

lemma one_add_zeta_mul_emb (w : R) :
    (1 + ζ) * emb w =
      ((w.re + w.im : ℤ) : 𝓞 K5) + (w.re + w.im : ℤ) * ζ +
      (0 : ℤ) * ζ ^ 2 + (-w.im : ℤ) * ζ ^ 3 := by
  simp only [emb_def]
  push_cast
  ring_nf
  simp only [ζ4]
  ring

lemma ω_inv_mod5 : ω_inv = (2 : R) * ω₀ ^ 4 - 5 * ⟨1, 1⟩ := by
  ext <;> simp [ω_inv, ω₀, pow_succ, pow_zero]

lemma mod5_pin_m_and_r {x y : R} (hxy5 : (5 : ℤ) ∣ (tr2 x - tr2 y))
    {m r a0 : ℕ} (hm : m ∈ Finset.range 5) (hr : r ∈ Finset.range 5) (ha0 : a0 ∈ Finset.range 5)
    {C T : ℤ} (hC5 : ¬ (5 : ℤ) ∣ C) (hT5 : ¬ (5 : ℤ) ∣ T)
    {q1 : 𝓞 K5} {q2 : R}
    (heq1 : emb x + ζ * emb y = ζ ^ m * emb (ω₀ ^ r) * ((C : 𝓞 K5) + 5 * q1))
    (heq2 : x + y = 2 * ω₀ ^ a0 * ((T : R) + 5 * q2)) :
    m = 3 ∧ r = (a0 + 1) % 5 := by
  set u : R := (C : R) * ω₀ ^ r
  have hu5 : ¬ (5 : ℤ) ∣ tr2 u := by
    rw [← sqrt5_dvd_iff]
    intro hd
    have hCu : sqrt5 ∣ (C : R) := by
      have h1 : (C : R) = u * ω_inv ^ r := by
        dsimp [u]
        rw [mul_assoc, ← mul_pow, ω₀_mul_inv, one_pow, mul_one]
      rw [h1]
      exact dvd_mul_of_dvd_left hd _
    rw [sqrt5_dvd_iff, tr2_intCast] at hCu
    rcases Int.Prime.dvd_mul' Nat.prime_five hCu with h2 | hC
    · norm_num at h2
    · exact hC5 hC
  obtain ⟨b0, b1, b2, b3, hq1⟩ := exists_coord5 (ζ ^ m * emb (ω₀ ^ r) * q1)
  have hmain : emb x + ζ * emb y =
      ζ ^ m * emb u + ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ +
      (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
    have heu : emb u = (C : 𝓞 K5) * emb (ω₀ ^ r) := by dsimp [u]; rw [map_mul, map_intCast]
    calc emb x + ζ * emb y = ζ ^ m * emb (ω₀ ^ r) * (C : 𝓞 K5) +
          5 * (ζ ^ m * emb (ω₀ ^ r) * q1) := by rw [heq1]; ring
      _ = ζ ^ m * emb u + 5 * ((b0 : 𝓞 K5) + b1 * ζ + b2 * ζ ^ 2 + b3 * ζ ^ 3) := by
          rw [heu, hq1]; ring
      _ = ζ ^ m * emb u + ((5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ +
          (5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by push_cast; ring
  rw [emb_add_zeta_mul] at hmain
  rw [Finset.mem_range] at hm hr ha0
  have hm3 : m = 3 := by
    obtain ⟨kxy, hkxy⟩ := hxy5
    dsimp [tr2] at hkxy
    interval_cases m
    · exfalso
      have hc : ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
          (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
          ((u.re + 5 * b0 : ℤ) : 𝓞 K5) + (5 * b1 : ℤ) * ζ +
          (-u.im + 5 * b2 : ℤ) * ζ ^ 2 + (-u.im + 5 * b3 : ℤ) * ζ ^ 3 := by
        rw [hmain]; simp only [pow_zero, one_mul, emb_def]; push_cast; ring
      obtain ⟨h0, h1, h2, -⟩ := coord5_eq hc
      exact hu5 ⟨kxy - 2 * b0 + 2 * b1 + b2, by dsimp [tr2]; omega⟩
    · exfalso
      have hc : ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
          (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
          ((u.im + 5 * b0 : ℤ) : 𝓞 K5) + (u.re + u.im + 5 * b1 : ℤ) * ζ +
          (u.im + 5 * b2 : ℤ) * ζ ^ 2 + (5 * b3 : ℤ) * ζ ^ 3 := by
        rw [hmain]; simp only [pow_one, emb_def]; push_cast; ring_nf; simp only [ζ4]; ring
      obtain ⟨h0, h1, h2, -⟩ := coord5_eq hc
      exact hu5 ⟨-kxy + 2 * b0 - 2 * b1 - b2, by dsimp [tr2]; omega⟩
    · exfalso
      have hc : ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
          (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
          ((5 * b0 : ℤ) : 𝓞 K5) + (u.im + 5 * b1 : ℤ) * ζ +
          (u.re + u.im + 5 * b2 : ℤ) * ζ ^ 2 + (u.im + 5 * b3 : ℤ) * ζ ^ 3 := by
        rw [hmain]; simp only [emb_def]; push_cast; ring_nf; simp only [ζ5, ζ4]; ring
      obtain ⟨h0, h1, h2, -⟩ := coord5_eq hc
      have h5_2u : (5 : ℤ) ∣ 2 * tr2 u := by
        refine ⟨u.re + u.im + kxy - 2 * b0 + 2 * b1 + b2, ?_⟩
        dsimp [tr2]; omega
      rcases Int.Prime.dvd_mul' Nat.prime_five h5_2u with h2' | htu
      · norm_num at h2'
      · exact hu5 htu
    · rfl
    · exfalso
      have hc : ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
          (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
          ((-u.re + 5 * b0 : ℤ) : 𝓞 K5) + (-u.re - u.im + 5 * b1 : ℤ) * ζ +
          (-u.re - u.im + 5 * b2 : ℤ) * ζ ^ 2 + (-u.re + 5 * b3 : ℤ) * ζ ^ 3 := by
        rw [hmain]; simp only [emb_def]; push_cast; ring_nf; simp only [ζ7, ζ6, ζ4]; ring
      obtain ⟨h0, h1, h2, -⟩ := coord5_eq hc
      have h5_3u : (5 : ℤ) ∣ 3 * tr2 u := by
        refine ⟨u.re + kxy - 2 * b0 + 2 * b1 + b2, ?_⟩
        dsimp [tr2]; omega
      rcases Int.Prime.dvd_mul' Nat.prime_five h5_3u with h3' | htu
      · norm_num at h3'
      · exact hu5 htu
  subst hm3
  set w : R := -ω_inv * u
  have hw_eq : ζ ^ 3 * emb u = (1 + ζ) * emb w := by
    have h1 : emb w = -emb ω_inv * emb u := by dsimp [w]; rw [map_mul, map_neg]
    rw [h1, zeta3_eq_neg_one_add_zeta]; ring
  rw [hw_eq, one_add_zeta_mul_emb] at hmain
  have hc : ((x.re + y.im : ℤ) : 𝓞 K5) + (y.re + y.im : ℤ) * ζ +
      (y.im - x.im : ℤ) * ζ ^ 2 + (-x.im : ℤ) * ζ ^ 3 =
      ((w.re + w.im + 5 * b0 : ℤ) : 𝓞 K5) + (w.re + w.im + 5 * b1 : ℤ) * ζ +
      (5 * b2 : ℤ) * ζ ^ 2 + (-w.im + 5 * b3 : ℤ) * ζ ^ 3 := by
    rw [hmain]; push_cast; ring
  obtain ⟨h0, h1, h2, h3⟩ := coord5_eq hc
  have h5_xy_w : (5 : R) ∣ (x + y) - 2 * w := by
    rw [five_dvd_R_iff]
    refine ⟨⟨b0 + b1 - 2 * b2 + 2 * b3, ?_⟩, ⟨b2 - 2 * b3, ?_⟩⟩
    · simp; omega
    · simp; omega
  have h5_xy_T : (5 : R) ∣ (x + y) - ((2 * T : ℤ) : R) * ω₀ ^ a0 := by
    refine ⟨2 * ω₀ ^ a0 * q2, ?_⟩
    rw [heq2]; push_cast; ring
  have h5_Tw : (5 : R) ∣ ((2 * T : ℤ) : R) * ω₀ ^ a0 - 2 * w := by
    have he : ((2 * T : ℤ) : R) * ω₀ ^ a0 - 2 * w =
        ((x + y) - 2 * w) - ((x + y) - ((2 * T : ℤ) : R) * ω₀ ^ a0) := by ring
    rw [he]
    exact dvd_sub h5_xy_w h5_xy_T
  have h2T : ¬ (5 : ℤ) ∣ (2 * T) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim (by norm_num) hT5
  have h2C : ¬ (5 : ℤ) ∣ (-2 * C) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim (by norm_num) hC5
  have h4C : ¬ (5 : ℤ) ∣ (-4 * C) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim (by norm_num) hC5
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have h2w : 2 * w = ((-4 * C : ℤ) : R) * ω₀ ^ 4 + 5 * ((2 * C : R) * ⟨1, 1⟩) := by
      dsimp [w, u]
      rw [pow_zero, mul_one, ω_inv_mod5]
      push_cast; ring
    have h5_4 : (5 : R) ∣ ((2 * T : ℤ) : R) * ω₀ ^ a0 - ((-4 * C : ℤ) : R) * ω₀ ^ 4 := by
      have he : ((2 * T : ℤ) : R) * ω₀ ^ a0 - ((-4 * C : ℤ) : R) * ω₀ ^ 4 =
          (((2 * T : ℤ) : R) * ω₀ ^ a0 - 2 * w) + 5 * ((2 * C : R) * ⟨1, 1⟩) := by
        rw [h2w]; ring
      rw [he]
      exact dvd_add h5_Tw (dvd_mul_right 5 _)
    have ha4 : a0 = 4 := om_pow_mod5_inj h2T h4C (Finset.mem_range.mpr ha0) (by simp) h5_4
    omega
  · have h2w : 2 * w = ((-2 * C : ℤ) : R) * ω₀ ^ (r - 1) := by
      dsimp [w, u]
      have hr' : ω₀ ^ r = ω₀ * ω₀ ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      rw [hr']
      calc 2 * (-ω_inv * ((C : R) * (ω₀ * ω₀ ^ (r - 1))))
          = (-2 * (C : R)) * ((ω₀ * ω_inv) * ω₀ ^ (r - 1)) := by ring
        _ = ((-2 * C : ℤ) : R) * ω₀ ^ (r - 1) := by rw [ω₀_mul_inv, one_mul]; push_cast; ring
    rw [h2w] at h5_Tw
    have ha_eq : a0 = r - 1 :=
      om_pow_mod5_inj h2T h2C (Finset.mem_range.mpr ha0) (Finset.mem_range.mpr (by omega)) h5_Tw
    omega

lemma shift_exp_plus {e0 e : ℕ} (he0 : e0 < 5) (he : e = (e0 + 1) % 5) (τ : R) :
    ∃ τ' : R, (IsUnit (ω_inv) → τ' = τ ∨ τ' = ω_inv * τ) ∧
      ω₀ ^ e * τ ^ 5 = ω₀ ^ (e0 + 1) * τ' ^ 5 := by
  by_cases h4 : e0 < 4
  · have he' : e = e0 + 1 := by omega
    exact ⟨τ, fun _ => Or.inl rfl, by rw [he']⟩
  · have he04 : e0 = 4 := by omega
    have he' : e = 0 := by omega
    refine ⟨ω_inv * τ, fun _ => Or.inr rfl, ?_⟩
    rw [he', he04, pow_zero, one_mul, mul_pow, ← mul_assoc, ← mul_pow, ω₀_mul_inv, one_pow, one_mul]

lemma shift_exp_minus {e0 e : ℕ} (he0 : e0 < 5) (he : e = (e0 + 4) % 5) (τ : R) :
    ∃ τ' : R, ω₀ ^ e * τ ^ 5 = ω_inv * ω₀ ^ e0 * τ' ^ 5 := by
  rcases Nat.eq_zero_or_pos e0 with rfl | hpos
  · have he' : e = 4 := by omega
    refine ⟨ω₀ * τ, ?_⟩
    rw [he', pow_zero, mul_one, mul_pow]
    calc ω₀ ^ 4 * τ ^ 5 = (ω₀ * ω_inv) * (ω₀ ^ 4 * τ ^ 5) := by rw [ω₀_mul_inv, one_mul]
      _ = ω_inv * (ω₀ ^ 5 * τ ^ 5) := by ring
  · have he' : e = e0 - 1 := by omega
    refine ⟨τ, ?_⟩
    have hpow : ω₀ ^ e0 = ω₀ * ω₀ ^ (e0 - 1) := by
      conv_lhs => rw [show e0 = (e0 - 1) + 1 by omega, pow_succ']
    rw [he', hpow]
    calc ω₀ ^ (e0 - 1) * τ ^ 5 = (ω₀ * ω_inv) * (ω₀ ^ (e0 - 1) * τ ^ 5) := by
          rw [ω₀_mul_inv, one_mul]
      _ = ω_inv * (ω₀ * ω₀ ^ (e0 - 1)) * τ ^ 5 := by ring

lemma pin_exp_plus {f0 fk : R} {s0 sk : ℤ} {e0 ek : ℕ} {τ0 τk : R}
    (hs0 : ¬ (5 : ℤ) ∣ s0) (hsk : ¬ (5 : ℤ) ∣ sk)
    (he0 : e0 ∈ Finset.range 5) (hek : ek ∈ Finset.range 5)
    (hτ0 : ¬ sqrt5 ∣ τ0) (hτk : ¬ sqrt5 ∣ τk)
    (hf0 : f0 = (s0 : R) * ω₀ ^ e0 * τ0 ^ 5)
    (hfk : fk = (sk : R) * ω₀ ^ ek * τk ^ 5)
    (hcong : (5 : R) ∣ fk - 2 * ω₀ * f0) :
    ek = (e0 + 1) % 5 := by
  obtain ⟨C0, q0, hC0⟩ := R_pow5_cong_int τ0
  obtain ⟨Ck, qk, hCk⟩ := R_pow5_cong_int τk
  have h5C0 : ¬ (5 : ℤ) ∣ C0 := not_five_dvd_of_pow5_cong_int hτ0 hC0
  have h5Ck : ¬ (5 : ℤ) ∣ Ck := not_five_dvd_of_pow5_cong_int hτk hCk
  have h5_1 : (5 : R) ∣ ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((2 * s0 * C0 : ℤ) : R) * (ω₀ * ω₀ ^ e0) := by
    have hdiff : ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((2 * s0 * C0 : ℤ) : R) * (ω₀ * ω₀ ^ e0) =
        (fk - 2 * ω₀ * f0) - 5 * ((sk : R) * ω₀ ^ ek * qk - 2 * (s0 : R) * ω₀ * ω₀ ^ e0 * q0) := by
      rw [hf0, hfk, hC0, hCk]; push_cast; ring
    rw [hdiff]
    exact dvd_sub hcong (dvd_mul_right 5 _)
  have hskCk : ¬ (5 : ℤ) ∣ (sk * Ck) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim hsk h5Ck
  have hs0C0 : ¬ (5 : ℤ) ∣ (2 * s0 * C0) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim
      (fun h => (Int.Prime.dvd_mul' Nat.prime_five h).elim (by norm_num) hs0) h5C0
  rw [Finset.mem_range] at he0 hek
  by_cases h4 : e0 < 4
  · have hpow : ω₀ * ω₀ ^ e0 = ω₀ ^ (e0 + 1) := by rw [pow_succ']
    rw [hpow] at h5_1
    have h := om_pow_mod5_inj hskCk hs0C0 (Finset.mem_range.mpr hek)
      (Finset.mem_range.mpr (by omega)) h5_1
    omega
  · have he04 : e0 = 4 := by omega
    subst he04
    have hω5 : ω₀ * ω₀ ^ 4 = (3 : R) * ω₀ ^ 0 + 5 * ⟨0, 1⟩ := by
      ext <;> simp [ω₀, pow_succ, pow_zero]
    have h5_0 : (5 : R) ∣ ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((6 * s0 * C0 : ℤ) : R) * ω₀ ^ 0 := by
      have he : ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((6 * s0 * C0 : ℤ) : R) * ω₀ ^ 0 =
          (((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((2 * s0 * C0 : ℤ) : R) * (ω₀ * ω₀ ^ 4)) +
          5 * (((2 * s0 * C0 : ℤ) : R) * ⟨0, 1⟩) := by
        rw [hω5]; push_cast; ring
      rw [he]
      exact dvd_add h5_1 (dvd_mul_right 5 _)
    have h6 : ¬ (5 : ℤ) ∣ (6 * s0 * C0) := fun hd =>
      (Int.Prime.dvd_mul' Nat.prime_five hd).elim
        (fun h => (Int.Prime.dvd_mul' Nat.prime_five h).elim (by norm_num) hs0) h5C0
    have h := om_pow_mod5_inj hskCk h6 (Finset.mem_range.mpr hek) (by simp) h5_0
    omega

lemma pin_exp_minus {f0 fk : R} {s0 sk : ℤ} {e0 ek : ℕ} {τ0 τk : R}
    (hs0 : ¬ (5 : ℤ) ∣ s0) (hsk : ¬ (5 : ℤ) ∣ sk)
    (he0 : e0 ∈ Finset.range 5) (hek : ek ∈ Finset.range 5)
    (hτ0 : ¬ sqrt5 ∣ τ0) (hτk : ¬ sqrt5 ∣ τk)
    (hf0 : f0 = (s0 : R) * ω₀ ^ e0 * τ0 ^ 5)
    (hfk : fk = (sk : R) * ω₀ ^ ek * τk ^ 5)
    (hcong : (5 : R) ∣ fk - 3 * ω_inv * f0) :
    ek = (e0 + 4) % 5 := by
  obtain ⟨C0, q0, hC0⟩ := R_pow5_cong_int τ0
  obtain ⟨Ck, qk, hCk⟩ := R_pow5_cong_int τk
  have h5C0 : ¬ (5 : ℤ) ∣ C0 := not_five_dvd_of_pow5_cong_int hτ0 hC0
  have h5Ck : ¬ (5 : ℤ) ∣ Ck := not_five_dvd_of_pow5_cong_int hτk hCk
  have h5_1 : (5 : R) ∣ ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((3 * s0 * C0 : ℤ) : R) * (ω_inv * ω₀ ^ e0) := by
    have hdiff : ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((3 * s0 * C0 : ℤ) : R) * (ω_inv * ω₀ ^ e0) =
        (fk - 3 * ω_inv * f0) - 5 * ((sk : R) * ω₀ ^ ek * qk - 3 * (s0 : R) * ω_inv * ω₀ ^ e0 * q0) := by
      rw [hf0, hfk, hC0, hCk]; push_cast; ring
    rw [hdiff]
    exact dvd_sub hcong (dvd_mul_right 5 _)
  have hskCk : ¬ (5 : ℤ) ∣ (sk * Ck) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim hsk h5Ck
  have h3s0C0 : ¬ (5 : ℤ) ∣ (3 * s0 * C0) := fun hd =>
    (Int.Prime.dvd_mul' Nat.prime_five hd).elim
      (fun h => (Int.Prime.dvd_mul' Nat.prime_five h).elim (by norm_num) hs0) h5C0
  rw [Finset.mem_range] at he0 hek
  rcases Nat.eq_zero_or_pos e0 with rfl | hpos
  · have h5_4 : (5 : R) ∣ ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((6 * s0 * C0 : ℤ) : R) * ω₀ ^ 4 := by
      have he : ((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((6 * s0 * C0 : ℤ) : R) * ω₀ ^ 4 =
          (((sk * Ck : ℤ) : R) * ω₀ ^ ek - ((3 * s0 * C0 : ℤ) : R) * (ω_inv * ω₀ ^ 0)) -
          5 * (((3 * s0 * C0 : ℤ) : R) * ⟨1, 1⟩) := by
        rw [pow_zero, mul_one, ω_inv_mod5]; push_cast; ring
      rw [he]
      exact dvd_sub h5_1 (dvd_mul_right 5 _)
    have h6 : ¬ (5 : ℤ) ∣ (6 * s0 * C0) := fun hd =>
      (Int.Prime.dvd_mul' Nat.prime_five hd).elim
        (fun h => (Int.Prime.dvd_mul' Nat.prime_five h).elim (by norm_num) hs0) h5C0
    have h := om_pow_mod5_inj hskCk h6 (Finset.mem_range.mpr hek) (by simp) h5_4
    omega
  · have hpow : ω_inv * ω₀ ^ e0 = ω₀ ^ (e0 - 1) := by
      have h1 : ω₀ ^ e0 = ω₀ * ω₀ ^ (e0 - 1) := by
        conv_lhs => rw [show e0 = (e0 - 1) + 1 by omega, pow_succ']
      rw [h1, ← mul_assoc, mul_comm ω_inv ω₀, ω₀_mul_inv, one_mul]
    rw [hpow] at h5_1
    have h := om_pow_mod5_inj hskCk h3s0C0 (Finset.mem_range.mpr hek)
      (Finset.mem_range.mpr (by omega)) h5_1
    omega

lemma factor_one_of_five {a b c d e t : R}
    (hab : IsCoprime a b) (hac : IsCoprime a c) (had : IsCoprime a d) (hae : IsCoprime a e)
    (heq : a * b * c * d * e = t ^ 5) :
    ∃ r ∈ Finset.range 5, ∃ τ : R, a = ω₀ ^ r * τ ^ 5 :=
  pow5_unit_of_coprime_R (a := a) (b := b * c * d * e) (c := t)
    (((hab.mul_right hac).mul_right had).mul_right hae) (by linear_combination heq)

lemma factor_five_pow5 {g0 g1 g2 g3 g4 t : R}
    (h01 : IsCoprime g0 g1) (h02 : IsCoprime g0 g2) (h03 : IsCoprime g0 g3) (h04 : IsCoprime g0 g4)
    (h12 : IsCoprime g1 g2) (h13 : IsCoprime g1 g3) (h14 : IsCoprime g1 g4)
    (h23 : IsCoprime g2 g3) (h24 : IsCoprime g2 g4) (h34 : IsCoprime g3 g4)
    (heq : g0 * g1 * g2 * g3 * g4 = t ^ 5) :
    ∃ e0 e1 e2 e3 e4 : ℕ,
      e0 ∈ Finset.range 5 ∧ e1 ∈ Finset.range 5 ∧ e2 ∈ Finset.range 5 ∧
      e3 ∈ Finset.range 5 ∧ e4 ∈ Finset.range 5 ∧
      ∃ τ0 τ1 τ2 τ3 τ4 : R,
        g0 = ω₀ ^ e0 * τ0 ^ 5 ∧ g1 = ω₀ ^ e1 * τ1 ^ 5 ∧ g2 = ω₀ ^ e2 * τ2 ^ 5 ∧
        g3 = ω₀ ^ e3 * τ3 ^ 5 ∧ g4 = ω₀ ^ e4 * τ4 ^ 5 := by
  obtain ⟨e0, he0, τ0, hτ0⟩ := factor_one_of_five (t := t) h01 h02 h03 h04 heq
  obtain ⟨e1, he1, τ1, hτ1⟩ := factor_one_of_five (t := t) h01.symm h12 h13 h14 (by linear_combination heq)
  obtain ⟨e2, he2, τ2, hτ2⟩ := factor_one_of_five (t := t) h02.symm h12.symm h23 h24 (by linear_combination heq)
  obtain ⟨e3, he3, τ3, hτ3⟩ := factor_one_of_five (t := t) h03.symm h13.symm h23.symm h34 (by linear_combination heq)
  obtain ⟨e4, he4, τ4, hτ4⟩ := factor_one_of_five (t := t) h04.symm h14.symm h24.symm h34.symm (by linear_combination heq)
  exact ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4, hτ0, hτ1, hτ2, hτ3, hτ4⟩

lemma factor_five_two {f0 f1 f2 f3 f4 t : R}
    (h01 : IsCoprime f0 f1) (h02 : IsCoprime f0 f2) (h03 : IsCoprime f0 f3) (h04 : IsCoprime f0 f4)
    (h12 : IsCoprime f1 f2) (h13 : IsCoprime f1 f3) (h14 : IsCoprime f1 f4)
    (h23 : IsCoprime f2 f3) (h24 : IsCoprime f2 f4) (h34 : IsCoprime f3 f4)
    (heq : f0 * f1 * f2 * f3 * f4 = 2 * t ^ 5) :
    ∃ s0 s1 s2 s3 s4 : ℤ,
      ((s0 = 2 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1) ∨
       (s0 = 1 ∧ s1 = 2 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 1) ∨
       (s0 = 1 ∧ s1 = 1 ∧ s2 = 2 ∧ s3 = 1 ∧ s4 = 1) ∨
       (s0 = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 2 ∧ s4 = 1) ∨
       (s0 = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ s3 = 1 ∧ s4 = 2)) ∧
      ∃ e0 e1 e2 e3 e4 : ℕ,
        e0 ∈ Finset.range 5 ∧ e1 ∈ Finset.range 5 ∧ e2 ∈ Finset.range 5 ∧
        e3 ∈ Finset.range 5 ∧ e4 ∈ Finset.range 5 ∧
        ∃ τ0 τ1 τ2 τ3 τ4 : R,
          f0 = (s0 : R) * ω₀ ^ e0 * τ0 ^ 5 ∧
          f1 = (s1 : R) * ω₀ ^ e1 * τ1 ^ 5 ∧
          f2 = (s2 : R) * ω₀ ^ e2 * τ2 ^ 5 ∧
          f3 = (s3 : R) * ω₀ ^ e3 * τ3 ^ 5 ∧
          f4 = (s4 : R) * ω₀ ^ e4 * τ4 ^ 5 := by
  have h2ne : (2 : R) ≠ 0 := by intro h; have := congr_arg QuadraticAlgebra.re h; simp at this
  have h2dvd : (2 : R) ∣ f0 * f1 * f2 * f3 * f4 := ⟨t ^ 5, heq⟩
  have h2_cases : (2 : R) ∣ f0 ∨ (2 : R) ∣ f1 ∨ (2 : R) ∣ f2 ∨ (2 : R) ∣ f3 ∨ (2 : R) ∣ f4 := by
    rcases prime_two_R.dvd_or_dvd h2dvd with h0123 | h4
    · rcases prime_two_R.dvd_or_dvd h0123 with h012 | h3
      · rcases prime_two_R.dvd_or_dvd h012 with h01' | h2
        · rcases prime_two_R.dvd_or_dvd h01' with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
  rcases h2_cases with ⟨g0, rfl⟩ | ⟨g1, rfl⟩ | ⟨g2, rfl⟩ | ⟨g3, rfl⟩ | ⟨g4, rfl⟩
  · have hprod : g0 * f1 * f2 * f3 * f4 = t ^ 5 :=
      mul_left_cancel₀ h2ne (by linear_combination heq)
    obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      h0, h1, h2, h3, h4⟩ := factor_five_pow5
        h01.of_mul_left_right h02.of_mul_left_right h03.of_mul_left_right h04.of_mul_left_right
        h12 h13 h14 h23 h24 h34 hprod
    exact ⟨2, 1, 1, 1, 1, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩,
      e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      by rw [h0]; push_cast; ring, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring⟩
  · have hprod : f0 * g1 * f2 * f3 * f4 = t ^ 5 :=
      mul_left_cancel₀ h2ne (by linear_combination heq)
    obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      h0, h1, h2, h3, h4⟩ := factor_five_pow5
        h01.of_mul_right_right h02 h03 h04
        h12.of_mul_left_right h13.of_mul_left_right h14.of_mul_left_right h23 h24 h34 hprod
    exact ⟨1, 2, 1, 1, 1, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩),
      e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      by rw [h0]; push_cast; ring, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring⟩
  · have hprod : f0 * f1 * g2 * f3 * f4 = t ^ 5 :=
      mul_left_cancel₀ h2ne (by linear_combination heq)
    obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      h0, h1, h2, h3, h4⟩ := factor_five_pow5
        h01 h02.of_mul_right_right h03 h04
        h12.of_mul_right_right h13 h14 h23.of_mul_left_right h24.of_mul_left_right h34 hprod
    exact ⟨1, 1, 2, 1, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)),
      e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      by rw [h0]; push_cast; ring, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring⟩
  · have hprod : f0 * f1 * f2 * g3 * f4 = t ^ 5 :=
      mul_left_cancel₀ h2ne (by linear_combination heq)
    obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      h0, h1, h2, h3, h4⟩ := factor_five_pow5
        h01 h02 h03.of_mul_right_right h04
        h12 h13.of_mul_right_right h14 h23.of_mul_right_right h24 h34.of_mul_left_right hprod
    exact ⟨1, 1, 1, 2, 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))),
      e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      by rw [h0]; push_cast; ring, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring⟩
  · have hprod : f0 * f1 * f2 * f3 * g4 = t ^ 5 :=
      mul_left_cancel₀ h2ne (by linear_combination heq)
    obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      h0, h1, h2, h3, h4⟩ := factor_five_pow5
        h01 h02 h03 h04.of_mul_right_right
        h12 h13 h14.of_mul_right_right h23 h24.of_mul_right_right h34.of_mul_right_right hprod
    exact ⟨1, 1, 1, 1, 2, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))),
      e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
      by rw [h0]; push_cast; ring, by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring,
      by rw [h3]; push_cast; ring, by rw [h4]; push_cast; ring⟩

lemma zeta_sub_zeta4_ne_zero : ζ - ζ ^ 4 ≠ 0 := by
  intro h
  have hc : ((1 : ℤ) : 𝓞 K5) + (2 : ℤ) * ζ + (1 : ℤ) * ζ ^ 2 + (1 : ℤ) * ζ ^ 3 = 0 := by
    push_cast; linear_combination h + ζ_cyc
  obtain ⟨h0, -, -, -⟩ := coord5_zero hc
  omega

lemma zeta2_sub_zeta3_ne_zero : ζ ^ 2 - ζ ^ 3 ≠ 0 := by
  intro h
  have hc : ((0 : ℤ) : 𝓞 K5) + (0 : ℤ) * ζ + (1 : ℤ) * ζ ^ 2 + (-1 : ℤ) * ζ ^ 3 = 0 := by
    push_cast; linear_combination h
  obtain ⟨-, -, h2, -⟩ := coord5_zero hc
  omega

lemma conj5_F_fixed {u v : 𝓞 K5} (huv : conj5 u = v) (hvu : conj5 v = u) (a : 𝓞 K5) :
    conj5 (u * a + v * conj5 a) = u * a + v * conj5 a := by
  rw [map_add, map_mul, map_mul, huv, hvu, conj5_involution]
  ring

lemma descent_step_alpha {x y z : R}
    (heq : x ^ 5 + y ^ 5 = 2 * z ^ 5) (hcop : IsCoprime x y)
    (hxy_ne : x ≠ y) (hz0 : z ≠ 0) (hz5 : ¬ sqrt5 ∣ z) :
    ∃ t : R, ∃ α1 : 𝓞 K5,
      t ≠ 0 ∧ ¬ sqrt5 ∣ t ∧ t.norm.natAbs < z.norm.natAbs ∧
      α1 ^ 5 + (conj5 α1) ^ 5 = 2 * (emb t) ^ 5 ∧
      IsCoprime α1 (conj5 α1) ∧
      (5 : 𝓞 K5) ∣ (1 - ζ) * (α1 - conj5 α1) ∧
      α1 ≠ conj5 α1 := by
  obtain ⟨h5_tr_diff, -, -⟩ := mod25_H1_R hz5 heq
  have h2ne_R : (2 : R) ≠ 0 := by
    intro h; have := congr_arg QuadraticAlgebra.re h; simp at this
  have h2ne_K : (2 : 𝓞 K5) ≠ 0 := by
    intro h
    have hc : ((2 : ℤ) : 𝓞 K5) + (0 : ℤ) * ζ + (0 : ℤ) * ζ ^ 2 + (0 : ℤ) * ζ ^ 3 = 0 := by
      push_cast; simp [h]
    obtain ⟨h0, -, -, -⟩ := coord5_zero hc; omega
  have h2_xy : (2 : R) ∣ (x + y) := two_dvd_add_of_two_dvd_pow5_add ⟨z ^ 5, heq⟩
  obtain ⟨M, hM⟩ := h2_xy
  set Q4 : R := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4
  have hMQ4 : M * Q4 = z ^ 5 := by
    apply mul_left_cancel₀ h2ne_R
    calc 2 * (M * Q4) = (2 * M) * Q4 := by ring
      _ = (x + y) * Q4 := by rw [← hM]
      _ = x ^ 5 + y ^ 5 := by dsimp [Q4]; ring
      _ = 2 * z ^ 5 := heq
  have hz5_cop : IsCoprime (z ^ 5) 5 := (isCoprime_five_R_of_not_sqrt5_dvd hz5).pow_left
  have hM5 : IsCoprime M 5 := (hMQ4 ▸ hz5_cop).of_mul_left_left
  have h2_5 : IsCoprime (2 : R) 5 := ⟨-2, 1, by ring⟩
  have hxy5_cop : IsCoprime (x + y) 5 := hM ▸ h2_5.mul_left hM5
  have hxy_x : IsCoprime (x + y) x := by
    have he : x + y = y + 1 * x := by ring
    rw [he]; exact hcop.symm.add_mul_right_left 1
  have hxy_Q4 : IsCoprime (x + y) Q4 := by
    have hQ4_eq : Q4 = 5 * x ^ 4 + (x + y) * (-4 * x ^ 3 + 3 * x ^ 2 * y - 2 * x * y ^ 2 + y ^ 3) := by
      dsimp [Q4]; ring
    rw [hQ4_eq]
    exact (hxy5_cop.mul_right hxy_x.pow_right).add_mul_left_right _
  have hMQ4_cop : IsCoprime M Q4 := (hM ▸ hxy_Q4).of_mul_left_right
  obtain ⟨a0, ha0, t, hM_eq⟩ := pow5_unit_of_coprime_R hMQ4_cop hMQ4
  have hxy_t : x + y = 2 * ω₀ ^ a0 * t ^ 5 := by rw [hM, hM_eq]; ring
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hz0
    exact (pow_eq_zero_iff (show 5 ≠ 0 by norm_num)).mp (by rw [← hMQ4, hM_eq]; ring)
  have ht5 : ¬ sqrt5 ∣ t := by
    intro hd
    have hM_s5 : sqrt5 ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    exact hz5 (prime_sqrt5.dvd_of_dvd_pow (hMQ4 ▸ dvd_mul_of_dvd_left hM_s5 Q4))
  have h2M_K : emb x + emb y = 2 * emb M := by
    have h := congr_arg emb hM
    simp only [map_add, map_mul, map_ofNat] at h
    exact h
  have hfac_K : (emb x + ζ * emb y) *
      (emb M * (emb x + ζ ^ 2 * emb y) * (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y)) =
      (emb z) ^ 5 := by
    apply mul_left_cancel₀ h2ne_K
    have hz_eq : (emb x) ^ 5 + (emb y) ^ 5 = 2 * (emb z) ^ 5 := by
      have h := congr_arg emb heq
      simp only [map_add, map_mul, map_pow, map_ofNat] at h
      exact h
    calc 2 * ((emb x + ζ * emb y) *
          (emb M * (emb x + ζ ^ 2 * emb y) * (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y)))
        = (2 * emb M) * (emb x + ζ * emb y) * (emb x + ζ ^ 2 * emb y) *
          (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y) := by ring
      _ = (emb x + emb y) * (emb x + ζ * emb y) * (emb x + ζ ^ 2 * emb y) *
          (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y) := by rw [← h2M_K]
      _ = (emb x) ^ 5 + (emb y) ^ 5 := (pow5_add_pow5_fac _ _).symm
      _ = 2 * (emb z) ^ 5 := hz_eq
  have hcop_K : IsCoprime (emb x) (emb y) := hcop.map emb
  have hz5_K : IsCoprime ((emb z) ^ 5) (5 : 𝓞 K5) := by
    have h := hz5_cop.map emb
    simp only [map_pow, map_ofNat] at h
    exact h
  have h1_5 : IsCoprime (emb x + ζ * emb y) (5 : 𝓞 K5) :=
    (hfac_K ▸ hz5_K).of_mul_left_left
  have hc0 : IsCoprime (emb x + ζ * emb y) (emb x + emb y) := by
    have h := isCoprime_add_zeta_pows hcop_K (i := 1) (j := 0) (by omega) (by omega) (by omega)
      (by simpa using h1_5)
    simpa using h
  have hcM : IsCoprime (emb x + ζ * emb y) (emb M) := by
    rw [h2M_K] at hc0
    exact hc0.of_mul_right_right
  have hc2 : IsCoprime (emb x + ζ * emb y) (emb x + ζ ^ 2 * emb y) := by
    simpa using isCoprime_add_zeta_pows hcop_K (i := 1) (j := 2) (by omega) (by omega) (by omega)
      (by simpa using h1_5)
  have hc3 : IsCoprime (emb x + ζ * emb y) (emb x + ζ ^ 3 * emb y) := by
    simpa using isCoprime_add_zeta_pows hcop_K (i := 1) (j := 3) (by omega) (by omega) (by omega)
      (by simpa using h1_5)
  have hc4 : IsCoprime (emb x + ζ * emb y) (emb x + ζ ^ 4 * emb y) := by
    simpa using isCoprime_add_zeta_pows hcop_K (i := 1) (j := 4) (by omega) (by omega) (by omega)
      (by simpa using h1_5)
  have hcop_fac : IsCoprime (emb x + ζ * emb y)
      (emb M * (emb x + ζ ^ 2 * emb y) * (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y)) :=
    ((hcM.mul_right hc2).mul_right hc3).mul_right hc4
  obtain ⟨α0, u0, hu0⟩ := exists_associated_pow_of_mul_eq_pow' hcop_fac hfac_K
  obtain ⟨m, hm, r, hr, η, hη⟩ := unit_form_K5 u0.isUnit
  set α' : 𝓞 K5 := α0 * emb η
  have hxy_α' : emb x + ζ * emb y = ζ ^ m * emb (ω₀ ^ r) * α' ^ 5 := by
    calc emb x + ζ * emb y = α0 ^ 5 * (u0 : 𝓞 K5) := hu0.symm
      _ = α0 ^ 5 * (ζ ^ m * emb (ω₀ ^ r) * (emb η) ^ 5) := by rw [hη]
      _ = ζ ^ m * emb (ω₀ ^ r) * α' ^ 5 := by dsimp [α']; ring
  obtain ⟨C, q1, hα'5⟩ := pow5_cong_int α'
  obtain ⟨T, q2, ht5_cong⟩ := R_pow5_cong_int t
  have hT5 : ¬ (5 : ℤ) ∣ T := not_five_dvd_of_pow5_cong_int ht5 ht5_cong
  have hC5 : ¬ (5 : ℤ) ∣ C := by
    rintro ⟨k, hk⟩
    have h5_α'5 : (5 : 𝓞 K5) ∣ α' ^ 5 := ⟨(k : 𝓞 K5) + q1, by rw [hα'5, hk]; push_cast; ring⟩
    have h5_lhs : (5 : 𝓞 K5) ∣ (emb x + ζ * emb y) :=
      hxy_α'.symm ▸ dvd_mul_of_dvd_right h5_α'5 _
    have h5u : IsUnit (5 : 𝓞 K5) := h1_5.isUnit_of_dvd' h5_lhs dvd_rfl
    have h5R : IsUnit (5 : R) := isUnit_of_emb_isUnit (by rw [map_ofNat]; exact h5u)
    have h5n := (norm_natAbs_eq_one_iff_isUnit 5).mpr h5R
    have h25 : (5 : R).norm.natAbs = 25 := by decide
    omega
  obtain ⟨hm3, hr_eq⟩ := mod5_pin_m_and_r h5_tr_diff hm hr ha0 hC5 hT5
    (hα'5 ▸ hxy_α') (ht5_cong ▸ hxy_t)
  subst hm3
  have hα_ex : ∃ α : 𝓞 K5, emb x + ζ * emb y = emb (ω₀ ^ a0) * (1 + ζ) * α ^ 5 := by
    have ha0_lt : a0 < 5 := Finset.mem_range.mp ha0
    by_cases h4 : a0 < 4
    · have hr' : r = a0 + 1 := by omega
      refine ⟨-α', ?_⟩
      have hω_succ : emb (ω₀ ^ (a0 + 1)) = emb (ω₀ ^ a0) * emb ω₀ := by
        rw [pow_succ, map_mul]
      rw [hxy_α', hr', hω_succ, one_add_zeta_eq]; ring
    · have ha4 : a0 = 4 := by omega
      have hr0 : r = 0 := by omega
      refine ⟨-emb ω_inv * α', ?_⟩
      rw [hxy_α', hr0, ha4, pow_zero, map_one, mul_one]
      have hω : emb (ω₀ ^ 4) * emb ω₀ * (emb ω_inv) ^ 5 = 1 := by
        rw [← map_mul, ← map_pow, ← map_mul, ← pow_succ, ← mul_pow, ω₀_mul_inv, one_pow, map_one]
      calc ζ ^ 3 * α' ^ 5 = (emb (ω₀ ^ 4) * emb ω₀ * (emb ω_inv) ^ 5) * (ζ ^ 3 * α' ^ 5) := by
            rw [hω, one_mul]
        _ = emb (ω₀ ^ 4) * (-ζ ^ 3 * emb ω₀) * (-emb ω_inv * α') ^ 5 := by ring
        _ = emb (ω₀ ^ 4) * (1 + ζ) * (-emb ω_inv * α') ^ 5 := by rw [← one_add_zeta_eq]
  obtain ⟨α, hα⟩ := hα_ex
  have hα_conj : emb x + ζ ^ 4 * emb y = emb (ω₀ ^ a0) * (1 + ζ ^ 4) * (conj5 α) ^ 5 := by
    have h := congr_arg conj5 hα
    rw [map_add, map_mul, map_mul, map_mul, map_add, map_one,
      conj5_emb, conj5_emb, conj5_emb, conj5_ζ, map_pow (f := conj5) α 5] at h
    exact h
  have hα5_eq : α ^ 5 + (conj5 α) ^ 5 = 2 * (emb t) ^ 5 := by
    have hcomb : (1 - ζ) * (emb x + ζ ^ 4 * emb y) + (ζ ^ 4 - 1) * (emb x + ζ * emb y) +
        (ζ - ζ ^ 4) * (emb x + emb y) = 0 := by ring
    have hxy_K : emb x + emb y = emb (ω₀ ^ a0) * 2 * (emb t) ^ 5 := by
      have h := congr_arg emb hxy_t
      rw [map_add, map_mul, map_mul, map_ofNat, map_pow (f := emb) t 5] at h
      linear_combination h
    rw [hα, hα_conj, hxy_K] at hcomb
    have hfact : emb (ω₀ ^ a0) * (ζ ^ 4 - ζ) * (α ^ 5 + (conj5 α) ^ 5 - 2 * (emb t) ^ 5) = 0 := by
      have h1 : (1 - ζ) * (1 + ζ ^ 4) = ζ ^ 4 - ζ := by
        calc (1 - ζ) * (1 + ζ ^ 4) = 1 + ζ ^ 4 - ζ - ζ ^ 5 := by ring
          _ = ζ ^ 4 - ζ := by rw [ζ_pow5]; ring
      have h2 : (ζ ^ 4 - 1) * (1 + ζ) = ζ ^ 4 - ζ := by
        calc (ζ ^ 4 - 1) * (1 + ζ) = ζ ^ 4 + ζ ^ 5 - 1 - ζ := by ring
          _ = ζ ^ 4 - ζ := by rw [ζ_pow5]; ring
      linear_combination hcomb - emb (ω₀ ^ a0) * (conj5 α) ^ 5 * h1 - emb (ω₀ ^ a0) * α ^ 5 * h2
    have hω_ne : emb (ω₀ ^ a0) ≠ 0 := ((isUnit_ω₀.pow a0).map emb).ne_zero
    have hzz_ne : ζ ^ 4 - ζ ≠ 0 := fun h => zeta_sub_zeta4_ne_zero (by linear_combination -h)
    have h0 := (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero hω_ne hzz_ne)
    exact sub_eq_zero.mp h0
  have hxy_diff_K : (ζ - ζ ^ 4) * emb (x - y) =
      emb (ω₀ ^ (a0 + 2)) * ((conj5 α) ^ 5 - α ^ 5) := by
    have h1 : (1 + ζ) * (emb x + ζ ^ 4 * emb y) - (1 + ζ ^ 4) * (emb x + ζ * emb y) =
        (ζ - ζ ^ 4) * emb (x - y) := by
      rw [map_sub]
      calc (1 + ζ) * (emb x + ζ ^ 4 * emb y) - (1 + ζ ^ 4) * (emb x + ζ * emb y)
          = (ζ - ζ ^ 4) * emb x + (ζ ^ 4 - ζ) * emb y + (ζ ^ 5 - ζ ^ 5) * emb y := by ring
        _ = (ζ - ζ ^ 4) * (emb x - emb y) := by ring
    have h2 : (1 + ζ) * (1 + ζ ^ 4) = emb (ω₀ ^ 2) := by
      rw [pow_two, map_mul, emb_ω₀]; ring_nf; simp only [ζ6, ζ5, ζ4]; ring
    rw [← h1, hα, hα_conj, pow_add, map_mul, ← h2]
    ring
  have hα5_cop5 : IsCoprime (α ^ 5) (5 : 𝓞 K5) := (hα ▸ h1_5).of_mul_left_right
  have hα_cop5 : IsCoprime α (5 : 𝓞 K5) := by
    obtain ⟨u1, u2, hu12⟩ := hα5_cop5
    exact ⟨u1 * α ^ 4, u2, by linear_combination hu12⟩
  have hα_conj_cop : IsCoprime α (conj5 α) := by
    have h := hc4
    rw [hα, hα_conj] at h
    have h5 : IsCoprime (α ^ 5) ((conj5 α) ^ 5) := h.of_mul_left_right.of_mul_right_right
    obtain ⟨u1, u2, hu12⟩ := h5
    exact ⟨u1 * α ^ 4, u2 * (conj5 α) ^ 4, by linear_combination hu12⟩
  obtain ⟨j, -, h5_lam_diff⟩ := exists_shift_five_dvd_lam_diff hα_cop5
  set α1 : 𝓞 K5 := ζ ^ j * α
  have hα1_pow5 : α1 ^ 5 = α ^ 5 := by
    dsimp [α1]; rw [mul_pow, ← pow_mul, Nat.mul_comm j 5, pow_mul, ζ_pow5, one_pow, one_mul]
  have hα1c_pow5 : (conj5 α1) ^ 5 = (conj5 α) ^ 5 := by
    rw [← map_pow, hα1_pow5, map_pow]
  have hα1_eq : α1 ^ 5 + (conj5 α1) ^ 5 = 2 * (emb t) ^ 5 := by
    rw [hα1_pow5, hα1c_pow5]; exact hα5_eq
  have hα1_cop : IsCoprime α1 (conj5 α1) := by
    have hzu : IsUnit (ζ ^ j) := isUnit_zeta_pow j
    have hzuc : IsUnit (conj5 (ζ ^ j)) := hzu.map conj5
    dsimp [α1]
    rw [map_mul]
    exact (isCoprime_of_isUnit_right hzuc).mul_right
      ((isCoprime_of_isUnit_left hzu).mul_left hα_conj_cop)
  have hα1_ne : α1 ≠ conj5 α1 := by
    intro hfix
    have h5eq : (conj5 α) ^ 5 = α ^ 5 := by rw [← hα1c_pow5, ← hα1_pow5, ← hfix]
    rw [h5eq, sub_self, mul_zero] at hxy_diff_K
    have hxy0 : emb (x - y) = 0 := (mul_eq_zero.mp hxy_diff_K).resolve_left zeta_sub_zeta4_ne_zero
    exact hxy_ne (sub_eq_zero.mp (emb_injective (by rw [hxy0, map_zero])))
  have hQ4_not_unit : ¬ IsUnit Q4 := by
    intro hQ4u
    have heQ4 : emb Q4 = (emb x + ζ * emb y) * (emb x + ζ ^ 2 * emb y) *
        (emb x + ζ ^ 3 * emb y) * (emb x + ζ ^ 4 * emb y) := by
      apply mul_left_cancel₀ (show emb (x + y) ≠ 0 by
        intro h0
        have hxy0 : x + y = 0 := emb_injective (by rw [h0, map_zero])
        have h2M0 : M = 0 := mul_left_cancel₀ h2ne_R (by rw [← hM, hxy0, mul_zero])
        exact hz0 ((pow_eq_zero_iff (show 5 ≠ 0 by norm_num)).mp (by rw [← hMQ4, h2M0, zero_mul])))
      have h1 : emb (x + y) * emb Q4 = (emb x) ^ 5 + (emb y) ^ 5 := by
        rw [← map_mul]; dsimp [Q4]
        have : (x + y) * (x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4) = x ^ 5 + y ^ 5 := by ring
        rw [this]; simp
      rw [h1, map_add, pow5_add_pow5_fac]; ring
    have hQ4u_K : IsUnit (emb Q4) := hQ4u.map emb
    rw [heQ4] at hQ4u_K
    have h1u : IsUnit (emb x + ζ * emb y) :=
      isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hQ4u_K))
    rw [hα] at h1u
    have hα5u : IsUnit (α ^ 5) := isUnit_of_mul_isUnit_right h1u
    have hαu : IsUnit α := by
      obtain ⟨w, hw⟩ := hα5u.exists_right_inv
      exact ⟨⟨α, α ^ 4 * w, by linear_combination hw, by linear_combination hw⟩, rfl⟩
    have hα1u : IsUnit α1 := (isUnit_zeta_pow j).mul hαu
    have hfix : conj5 α1 = α1 := unit_fixed_of_five_dvd_lam_diff hα1u h5_lam_diff
    exact hα1_ne hfix.symm
  have ht_lt_z : t.norm.natAbs < z.norm.natAbs := by
    have hω_n : ω₀.norm.natAbs = 1 := by decide
    have hMQ4_n : t.norm.natAbs ^ 5 * Q4.norm.natAbs = z.norm.natAbs ^ 5 := by
      have hn := congr_arg (fun w : R => w.norm.natAbs) hMQ4
      rw [hM_eq] at hn
      simp only [map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hω_n, one_pow, one_mul] at hn
      exact hn
    have ht_pos : 0 < t.norm.natAbs := Int.natAbs_pos.mpr (fun h => ht0 (R_norm_eq_zero h))
    have hz_pos : 0 < z.norm.natAbs := Int.natAbs_pos.mpr (fun h => hz0 (R_norm_eq_zero h))
    have hQ4_ge2 : 2 ≤ Q4.norm.natAbs := by
      have hQ4_ne0 : Q4.norm.natAbs ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hMQ4_n
        have : 0 < z.norm.natAbs ^ 5 := pow_pos hz_pos 5
        omega
      have hQ4_ne1 : Q4.norm.natAbs ≠ 1 := fun h1 =>
        hQ4_not_unit ((norm_natAbs_eq_one_iff_isUnit Q4).mp h1)
      omega
    by_contra hge
    have hle : z.norm.natAbs ≤ t.norm.natAbs := by omega
    have hpow_le : z.norm.natAbs ^ 5 ≤ t.norm.natAbs ^ 5 := Nat.pow_le_pow_left hle 5
    have hpow_pos : 0 < t.norm.natAbs ^ 5 := pow_pos ht_pos 5
    nlinarith
  exact ⟨t, α1, ht0, ht5, ht_lt_z, hα1_eq, hα1_cop, h5_lam_diff, hα1_ne⟩

lemma descent_step_real_factors {t : R} {α1 : 𝓞 K5}
    (ht5 : ¬ sqrt5 ∣ t)
    (hα1_eq : α1 ^ 5 + (conj5 α1) ^ 5 = 2 * (emb t) ^ 5)
    (hα1_cop : IsCoprime α1 (conj5 α1))
    (h5_lam_diff : (5 : 𝓞 K5) ∣ (1 - ζ) * (α1 - conj5 α1))
    (hα1_ne : α1 ≠ conj5 α1) :
    ∃ f0 f1 f2 f3 f4 : R,
      f0 * f1 * f2 * f3 * f4 = 2 * t ^ 5 ∧
      f1 + f4 = -ω₀ * f0 ∧ f2 + f3 = ω_inv * f0 ∧ f1 ≠ f4 ∧
      IsCoprime f0 f1 ∧ IsCoprime f0 f2 ∧ IsCoprime f0 f3 ∧ IsCoprime f0 f4 ∧
      IsCoprime f1 f2 ∧ IsCoprime f1 f3 ∧ IsCoprime f1 f4 ∧
      IsCoprime f2 f3 ∧ IsCoprime f2 f4 ∧ IsCoprime f3 f4 ∧
      (5 : R) ∣ f1 - 2 * ω₀ * f0 ∧ (5 : R) ∣ f4 - 2 * ω₀ * f0 ∧
      (5 : R) ∣ f2 - 3 * ω_inv * f0 ∧ (5 : R) ∣ f3 - 3 * ω_inv * f0 := by
  set F0 : 𝓞 K5 := α1 + conj5 α1
  set F1 : 𝓞 K5 := ζ ^ 2 * α1 + ζ ^ 3 * conj5 α1
  set F2 : 𝓞 K5 := ζ ^ 4 * α1 + ζ * conj5 α1
  set F3 : 𝓞 K5 := ζ * α1 + ζ ^ 4 * conj5 α1
  set F4 : 𝓞 K5 := ζ ^ 3 * α1 + ζ ^ 2 * conj5 α1
  have hcz2 : conj5 (ζ ^ 2) = ζ ^ 3 := by
    rw [map_pow, conj5_ζ, ← pow_mul]; exact ζ8
  have hcz3 : conj5 (ζ ^ 3) = ζ ^ 2 := by
    rw [map_pow, conj5_ζ, ← pow_mul]
    calc ζ ^ 12 = (ζ ^ 5) ^ 2 * ζ ^ 2 := by ring
      _ = ζ ^ 2 := by rw [ζ_pow5]; ring
  have hcz4 : conj5 (ζ ^ 4) = ζ := by
    rw [map_pow, conj5_ζ, ← pow_mul]
    calc ζ ^ 16 = (ζ ^ 5) ^ 3 * ζ := by ring
      _ = ζ := by rw [ζ_pow5]; ring
  obtain ⟨f0, hf0⟩ := exists_emb_of_conj5_eq (w := F0) (by
    dsimp [F0]; rw [map_add, conj5_involution]; ring)
  obtain ⟨f1, hf1⟩ := exists_emb_of_conj5_eq (w := F1) (conj5_F_fixed hcz2 hcz3 α1)
  obtain ⟨f2, hf2⟩ := exists_emb_of_conj5_eq (w := F2) (conj5_F_fixed hcz4 conj5_ζ α1)
  obtain ⟨f3, hf3⟩ := exists_emb_of_conj5_eq (w := F3) (conj5_F_fixed conj5_ζ hcz4 α1)
  obtain ⟨f4, hf4⟩ := exists_emb_of_conj5_eq (w := F4) (conj5_F_fixed hcz3 hcz2 α1)
  have hF1' : F1 = ζ ^ 2 * (α1 + ζ * conj5 α1) := by dsimp [F1]; ring
  have hF2' : F2 = ζ ^ 4 * (α1 + ζ ^ 2 * conj5 α1) := by
    dsimp [F2]
    calc ζ ^ 4 * α1 + ζ * conj5 α1 = ζ ^ 4 * α1 + ζ ^ 5 * ζ * conj5 α1 := by rw [ζ_pow5, one_mul]
      _ = ζ ^ 4 * (α1 + ζ ^ 2 * conj5 α1) := by ring
  have hF3' : F3 = ζ * (α1 + ζ ^ 3 * conj5 α1) := by dsimp [F3]; ring
  have hF4' : F4 = ζ ^ 3 * (α1 + ζ ^ 4 * conj5 α1) := by
    dsimp [F4]
    calc ζ ^ 3 * α1 + ζ ^ 2 * conj5 α1 = ζ ^ 3 * α1 + ζ ^ 5 * ζ ^ 2 * conj5 α1 := by rw [ζ_pow5, one_mul]
      _ = ζ ^ 3 * (α1 + ζ ^ 4 * conj5 α1) := by ring
  have hF_prod : F0 * F1 * F2 * F3 * F4 = 2 * (emb t) ^ 5 := by
    rw [hF1', hF2', hF3', hF4']
    calc F0 * (ζ ^ 2 * (α1 + ζ * conj5 α1)) * (ζ ^ 4 * (α1 + ζ ^ 2 * conj5 α1)) *
          (ζ * (α1 + ζ ^ 3 * conj5 α1)) * (ζ ^ 3 * (α1 + ζ ^ 4 * conj5 α1))
        = (ζ ^ 5) ^ 2 * ((α1 + conj5 α1) * (α1 + ζ * conj5 α1) * (α1 + ζ ^ 2 * conj5 α1) *
          (α1 + ζ ^ 3 * conj5 α1) * (α1 + ζ ^ 4 * conj5 α1)) := by dsimp [F0]; ring
      _ = α1 ^ 5 + (conj5 α1) ^ 5 := by rw [ζ_pow5, one_pow, one_mul, ← pow5_add_pow5_fac]
      _ = 2 * (emb t) ^ 5 := hα1_eq
  have hf_prod : f0 * f1 * f2 * f3 * f4 = 2 * t ^ 5 := emb_injective (by
    simp only [map_mul, map_pow, map_ofNat, hf0, hf1, hf2, hf3, hf4]; exact hF_prod)
  have hf14 : f1 + f4 = -ω₀ * f0 := emb_injective (by
    simp only [map_add, map_mul, map_neg, hf0, hf1, hf4, emb_ω₀]
    dsimp [F0, F1, F4]; ring)
  have hf23 : f2 + f3 = ω_inv * f0 := emb_injective (by
    simp only [map_add, map_mul, hf0, hf2, hf3, emb_ω_inv]
    dsimp [F0, F2, F3]; ring)
  have hf14_ne : f1 ≠ f4 := by
    intro heq_f
    have hF14_eq : F1 = F4 := by rw [← hf1, ← hf4, heq_f]
    have hdiff0 : (ζ ^ 2 - ζ ^ 3) * (α1 - conj5 α1) = 0 := by
      dsimp [F1, F4] at hF14_eq; linear_combination hF14_eq
    exact hα1_ne (sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left zeta2_sub_zeta3_ne_zero))
  have h2_5 : IsCoprime (2 : R) 5 := ⟨-2, 1, by ring⟩
  have ht5_cop : IsCoprime t 5 := isCoprime_five_R_of_not_sqrt5_dvd ht5
  have h2t5_cop5 : IsCoprime (2 * (emb t) ^ 5) (5 : 𝓞 K5) := by
    have h1 : IsCoprime (2 * t ^ 5) 5 := h2_5.mul_left ht5_cop.pow_left
    have h := h1.map emb
    simp only [map_mul, map_pow, map_ofNat] at h
    exact h
  have hcop_Fi_5 : ∀ i < 5, IsCoprime (α1 + ζ ^ i * conj5 α1) (5 : 𝓞 K5) := by
    intro i hi
    have hprod' : (α1 + conj5 α1) * (α1 + ζ * conj5 α1) * (α1 + ζ ^ 2 * conj5 α1) *
        (α1 + ζ ^ 3 * conj5 α1) * (α1 + ζ ^ 4 * conj5 α1) = 2 * (emb t) ^ 5 := by
      rw [← pow5_add_pow5_fac, hα1_eq]
    rw [← hprod'] at h2t5_cop5
    interval_cases i
    · simpa using h2t5_cop5.of_mul_left_left.of_mul_left_left.of_mul_left_left.of_mul_left_left
    · simpa using h2t5_cop5.of_mul_left_left.of_mul_left_left.of_mul_left_left.of_mul_left_right
    · exact h2t5_cop5.of_mul_left_left.of_mul_left_left.of_mul_left_right
    · exact h2t5_cop5.of_mul_left_left.of_mul_left_right
    · exact h2t5_cop5.of_mul_left_right
  have hF_cop : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j →
      IsCoprime (α1 + ζ ^ i * conj5 α1) (α1 + ζ ^ j * conj5 α1) := fun i j hi hj hij =>
    isCoprime_add_zeta_pows hα1_cop hi hj hij (hcop_Fi_5 i hi)
  have hmul_u_cop : ∀ {A B : 𝓞 K5} {k1 k2 : ℕ}, IsCoprime A B →
      IsCoprime (ζ ^ k1 * A) (ζ ^ k2 * B) := fun {A B k1 k2} h =>
    (isCoprime_of_isUnit_right (isUnit_zeta_pow k2)).mul_right
      ((isCoprime_of_isUnit_left (isUnit_zeta_pow k1)).mul_left h)
  have h01 : IsCoprime f0 f1 := isCoprime_of_emb_isCoprime (by
    rw [hf0, hf1, hF1']; simpa [F0] using hmul_u_cop (k1 := 0) (k2 := 2) (hF_cop 0 1 (by omega) (by omega) (by omega)))
  have h02 : IsCoprime f0 f2 := isCoprime_of_emb_isCoprime (by
    rw [hf0, hf2, hF2']; simpa [F0] using hmul_u_cop (k1 := 0) (k2 := 4) (hF_cop 0 2 (by omega) (by omega) (by omega)))
  have h03 : IsCoprime f0 f3 := isCoprime_of_emb_isCoprime (by
    rw [hf0, hf3, hF3']; simpa [F0] using hmul_u_cop (k1 := 0) (k2 := 1) (hF_cop 0 3 (by omega) (by omega) (by omega)))
  have h04 : IsCoprime f0 f4 := isCoprime_of_emb_isCoprime (by
    rw [hf0, hf4, hF4']; simpa [F0] using hmul_u_cop (k1 := 0) (k2 := 3) (hF_cop 0 4 (by omega) (by omega) (by omega)))
  have h12 : IsCoprime f1 f2 := isCoprime_of_emb_isCoprime (by
    rw [hf1, hf2, hF1', hF2']; simpa using hmul_u_cop (k1 := 2) (k2 := 4) (hF_cop 1 2 (by omega) (by omega) (by omega)))
  have h13 : IsCoprime f1 f3 := isCoprime_of_emb_isCoprime (by
    rw [hf1, hf3, hF1', hF3']; simpa using hmul_u_cop (k1 := 2) (k2 := 1) (hF_cop 1 3 (by omega) (by omega) (by omega)))
  have h14 : IsCoprime f1 f4 := isCoprime_of_emb_isCoprime (by
    rw [hf1, hf4, hF1', hF4']; simpa using hmul_u_cop (k1 := 2) (k2 := 3) (hF_cop 1 4 (by omega) (by omega) (by omega)))
  have h23 : IsCoprime f2 f3 := isCoprime_of_emb_isCoprime (by
    rw [hf2, hf3, hF2', hF3']; simpa using hmul_u_cop (k1 := 4) (k2 := 1) (hF_cop 2 3 (by omega) (by omega) (by omega)))
  have h24 : IsCoprime f2 f4 := isCoprime_of_emb_isCoprime (by
    rw [hf2, hf4, hF2', hF4']; simpa using hmul_u_cop (k1 := 4) (k2 := 3) (hF_cop 2 4 (by omega) (by omega) (by omega)))
  have h34 : IsCoprime f3 f4 := isCoprime_of_emb_isCoprime (by
    rw [hf3, hf4, hF3', hF4']; simpa using hmul_u_cop (k1 := 1) (k2 := 3) (hF_cop 3 4 (by omega) (by omega) (by omega)))
  obtain ⟨qD, hqD⟩ := h5_lam_diff
  have hcong1 : (5 : R) ∣ f1 - 2 * ω₀ * f0 := five_dvd_of_emb_five_dvd (by
    rw [map_sub, map_mul, map_mul, map_ofNat, hf1, hf0, emb_ω₀]
    refine ⟨3 * ζ ^ 2 * qD - (F1 - (ζ ^ 2 + ζ ^ 3) * F0), ?_⟩
    have h2F1 : 2 * F1 = (ζ ^ 2 + ζ ^ 3) * F0 + (1 - ζ) * (α1 - conj5 α1) * ζ ^ 2 := by
      dsimp [F0, F1]; ring
    rw [hqD] at h2F1
    linear_combination 3 * h2F1)
  have hcong4 : (5 : R) ∣ f4 - 2 * ω₀ * f0 := five_dvd_of_emb_five_dvd (by
    rw [map_sub, map_mul, map_mul, map_ofNat, hf4, hf0, emb_ω₀]
    refine ⟨-3 * ζ ^ 2 * qD - (F4 - (ζ ^ 2 + ζ ^ 3) * F0), ?_⟩
    have h2F4 : 2 * F4 = (ζ ^ 2 + ζ ^ 3) * F0 - (1 - ζ) * (α1 - conj5 α1) * ζ ^ 2 := by
      dsimp [F0, F4]; ring
    rw [hqD] at h2F4
    linear_combination 3 * h2F4)
  have hcong2 : (5 : R) ∣ f2 - 3 * ω_inv * f0 := five_dvd_of_emb_five_dvd (by
    rw [map_sub, map_mul, map_mul, map_ofNat, hf2, hf0, emb_ω_inv]
    refine ⟨-3 * (ζ + ζ ^ 2 + ζ ^ 3) * qD - F2, ?_⟩
    have h2F2 : 2 * F2 = (ζ + ζ ^ 4) * F0 - (1 - ζ) * (α1 - conj5 α1) * (ζ + ζ ^ 2 + ζ ^ 3) := by
      dsimp [F0, F2]; ring
    rw [hqD] at h2F2
    linear_combination 3 * h2F2)
  have hcong3 : (5 : R) ∣ f3 - 3 * ω_inv * f0 := five_dvd_of_emb_five_dvd (by
    rw [map_sub, map_mul, map_mul, map_ofNat, hf3, hf0, emb_ω_inv]
    refine ⟨3 * (ζ + ζ ^ 2 + ζ ^ 3) * qD - F3, ?_⟩
    have h2F3 : 2 * F3 = (ζ + ζ ^ 4) * F0 + (1 - ζ) * (α1 - conj5 α1) * (ζ + ζ ^ 2 + ζ ^ 3) := by
      dsimp [F0, F3]; ring
    rw [hqD] at h2F3
    linear_combination 3 * h2F3)
  exact ⟨f0, f1, f2, f3, f4, hf_prod, hf14, hf23, hf14_ne,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, hcong1, hcong4, hcong2, hcong3⟩

lemma descent_step_R {x y z : R}
    (heq : x ^ 5 + y ^ 5 = 2 * z ^ 5) (hcop : IsCoprime x y)
    (hxy_ne : x ≠ y) (hz0 : z ≠ 0) (hz5 : ¬ sqrt5 ∣ z) :
    ∃ x' y' z' : R,
      x' ^ 5 + y' ^ 5 = 2 * z' ^ 5 ∧ IsCoprime x' y' ∧ x' ≠ y' ∧ z' ≠ 0 ∧
      ¬ sqrt5 ∣ z' ∧ z'.norm.natAbs < z.norm.natAbs := by
  obtain ⟨t, α1, ht0, ht5, ht_lt_z, hα1_eq, hα1_cop, h5_lam_diff, hα1_ne⟩ :=
    descent_step_alpha heq hcop hxy_ne hz0 hz5
  obtain ⟨f0, f1, f2, f3, f4, hf_prod, hf14, hf23, hf14_ne,
    h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
    hcong1, hcong4, hcong2, hcong3⟩ :=
    descent_step_real_factors ht5 hα1_eq hα1_cop h5_lam_diff hα1_ne
  have h2ne_R : (2 : R) ≠ 0 := by
    intro h; have := congr_arg QuadraticAlgebra.re h; simp at this
  obtain ⟨s0, s1, s2, s3, s4, hs_cases, e0, e1, e2, e3, e4,
    he0, he1, he2, he3, he4, τ0, τ1, τ2, τ3, τ4,
    hτ0_eq, hτ1_eq, hτ2_eq, hτ3_eq, hτ4_eq⟩ :=
    factor_five_two h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hf_prod
  have h2t5_ns5 : ¬ sqrt5 ∣ (2 * t ^ 5) := by
    intro hd
    rcases prime_sqrt5.dvd_or_dvd hd with h2s | ht5s
    · rw [sqrt5_dvd_iff] at h2s
      have : tr2 2 = 4 := by decide
      rw [this] at h2s; norm_num at h2s
    · exact ht5 (prime_sqrt5.dvd_of_dvd_pow ht5s)
  have hτ_ns5 : ∀ {f τ : R} {s : ℤ} {e : ℕ}, f ∣ 2 * t ^ 5 → f = (s : R) * ω₀ ^ e * τ ^ 5 →
      ¬ sqrt5 ∣ τ := by
    intro f τ s e hfd hfe hτs
    have hf_s5 : sqrt5 ∣ f := by
      rw [hfe]; exact dvd_mul_of_dvd_right (dvd_pow hτs (by norm_num)) _
    exact h2t5_ns5 (dvd_trans hf_s5 hfd)
  have hτ0_ns5 : ¬ sqrt5 ∣ τ0 := hτ_ns5 ⟨f1 * f2 * f3 * f4, by linear_combination -hf_prod⟩ hτ0_eq
  have hτ1_ns5 : ¬ sqrt5 ∣ τ1 := hτ_ns5 ⟨f0 * f2 * f3 * f4, by linear_combination -hf_prod⟩ hτ1_eq
  have hτ2_ns5 : ¬ sqrt5 ∣ τ2 := hτ_ns5 ⟨f0 * f1 * f3 * f4, by linear_combination -hf_prod⟩ hτ2_eq
  have hτ3_ns5 : ¬ sqrt5 ∣ τ3 := hτ_ns5 ⟨f0 * f1 * f2 * f4, by linear_combination -hf_prod⟩ hτ3_eq
  have hτ4_ns5 : ¬ sqrt5 ∣ τ4 := hτ_ns5 ⟨f0 * f1 * f2 * f3, by linear_combination -hf_prod⟩ hτ4_eq
  have hs_n5 : ¬ (5 : ℤ) ∣ s0 ∧ ¬ (5 : ℤ) ∣ s1 ∧ ¬ (5 : ℤ) ∣ s2 ∧ ¬ (5 : ℤ) ∣ s3 ∧ ¬ (5 : ℤ) ∣ s4 := by
    rcases hs_cases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      norm_num
  have he1_pin : e1 = (e0 + 1) % 5 :=
    pin_exp_plus hs_n5.1 hs_n5.2.1 he0 he1 hτ0_ns5 hτ1_ns5 hτ0_eq hτ1_eq hcong1
  have he4_pin : e4 = (e0 + 1) % 5 :=
    pin_exp_plus hs_n5.1 hs_n5.2.2.2.2 he0 he4 hτ0_ns5 hτ4_ns5 hτ0_eq hτ4_eq hcong4
  have he2_pin : e2 = (e0 + 4) % 5 :=
    pin_exp_minus hs_n5.1 hs_n5.2.2.1 he0 he2 hτ0_ns5 hτ2_ns5 hτ0_eq hτ2_eq hcong2
  have he3_pin : e3 = (e0 + 4) % 5 :=
    pin_exp_minus hs_n5.1 hs_n5.2.2.2.1 he0 he3 hτ0_ns5 hτ3_ns5 hτ0_eq hτ3_eq hcong3
  have he0_lt : e0 < 5 := Finset.mem_range.mp he0
  obtain ⟨τ1', -, hτ1'_pow⟩ := shift_exp_plus he0_lt he1_pin τ1
  obtain ⟨τ4', -, hτ4'_pow⟩ := shift_exp_plus he0_lt he4_pin τ4
  obtain ⟨τ2', hτ2'_pow⟩ := shift_exp_minus he0_lt he2_pin τ2
  obtain ⟨τ3', hτ3'_pow⟩ := shift_exp_minus he0_lt he3_pin τ3
  have hrel14 : (s1 : R) * τ1' ^ 5 + (s4 : R) * τ4' ^ 5 = (s0 : R) * (-τ0) ^ 5 := by
    have hωu : ω₀ ^ (e0 + 1) ≠ 0 := (isUnit_ω₀.pow (e0 + 1)).ne_zero
    apply mul_left_cancel₀ hωu
    have h1 : f1 = ω₀ ^ (e0 + 1) * ((s1 : R) * τ1' ^ 5) := by
      rw [hτ1_eq, mul_assoc, hτ1'_pow]; ring
    have h4 : f4 = ω₀ ^ (e0 + 1) * ((s4 : R) * τ4' ^ 5) := by
      rw [hτ4_eq, mul_assoc, hτ4'_pow]; ring
    have h0 : -ω₀ * f0 = ω₀ ^ (e0 + 1) * ((s0 : R) * (-τ0) ^ 5) := by
      rw [hτ0_eq, pow_succ']; ring
    calc ω₀ ^ (e0 + 1) * ((s1 : R) * τ1' ^ 5 + (s4 : R) * τ4' ^ 5)
        = f1 + f4 := by rw [h1, h4]; ring
      _ = -ω₀ * f0 := hf14
      _ = ω₀ ^ (e0 + 1) * ((s0 : R) * (-τ0) ^ 5) := h0
  have hrel23 : (s2 : R) * τ2' ^ 5 + (s3 : R) * τ3' ^ 5 = (s0 : R) * τ0 ^ 5 := by
    have hωu : ω_inv * ω₀ ^ e0 ≠ 0 := (isUnit_ω_inv.mul (isUnit_ω₀.pow e0)).ne_zero
    apply mul_left_cancel₀ hωu
    have h2 : f2 = (ω_inv * ω₀ ^ e0) * ((s2 : R) * τ2' ^ 5) := by
      rw [hτ2_eq, mul_assoc, hτ2'_pow]; ring
    have h3 : f3 = (ω_inv * ω₀ ^ e0) * ((s3 : R) * τ3' ^ 5) := by
      rw [hτ3_eq, mul_assoc, hτ3'_pow]; ring
    have h0 : ω_inv * f0 = (ω_inv * ω₀ ^ e0) * ((s0 : R) * τ0 ^ 5) := by
      rw [hτ0_eq]; ring
    calc (ω_inv * ω₀ ^ e0) * ((s2 : R) * τ2' ^ 5 + (s3 : R) * τ3' ^ 5)
        = f2 + f3 := by rw [h2, h3]; ring
      _ = ω_inv * f0 := hf23
      _ = (ω_inv * ω₀ ^ e0) * ((s0 : R) * τ0 ^ 5) := h0
  have hτ1'_ns5 : ¬ sqrt5 ∣ τ1' := by
    intro hd
    have h1 : sqrt5 ∣ ω₀ ^ e1 * τ1 ^ 5 := hτ1'_pow ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    have h2 : sqrt5 ∣ f1 := by rw [hτ1_eq, mul_assoc]; exact dvd_mul_of_dvd_right h1 _
    exact h2t5_ns5 (dvd_trans h2 ⟨f0 * f2 * f3 * f4, by linear_combination -hf_prod⟩)
  have hτ4'_ns5 : ¬ sqrt5 ∣ τ4' := by
    intro hd
    have h1 : sqrt5 ∣ ω₀ ^ e4 * τ4 ^ 5 := hτ4'_pow ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    have h2 : sqrt5 ∣ f4 := by rw [hτ4_eq, mul_assoc]; exact dvd_mul_of_dvd_right h1 _
    exact h2t5_ns5 (dvd_trans h2 ⟨f0 * f1 * f2 * f3, by linear_combination -hf_prod⟩)
  have hτ2'_ns5 : ¬ sqrt5 ∣ τ2' := by
    intro hd
    have h1 : sqrt5 ∣ ω₀ ^ e2 * τ2 ^ 5 := hτ2'_pow ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    have h2 : sqrt5 ∣ f2 := by rw [hτ2_eq, mul_assoc]; exact dvd_mul_of_dvd_right h1 _
    exact h2t5_ns5 (dvd_trans h2 ⟨f0 * f1 * f3 * f4, by linear_combination -hf_prod⟩)
  have hτ3'_ns5 : ¬ sqrt5 ∣ τ3' := by
    intro hd
    have h1 : sqrt5 ∣ ω₀ ^ e3 * τ3 ^ 5 := hτ3'_pow ▸ dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) _
    have h2 : sqrt5 ∣ f3 := by rw [hτ3_eq, mul_assoc]; exact dvd_mul_of_dvd_right h1 _
    exact h2t5_ns5 (dvd_trans h2 ⟨f0 * f1 * f2 * f4, by linear_combination -hf_prod⟩)
  have hτ0_neg_ns5 : ¬ sqrt5 ∣ (-τ0) := fun hd => hτ0_ns5 (dvd_neg.mp hd)
  rcases hs_cases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hnew_eq : τ1' ^ 5 + τ4' ^ 5 = 2 * (-τ0) ^ 5 := by
      push_cast at hrel14; simpa using hrel14
    have hnew_cop : IsCoprime τ1' τ4' := by
      have h1 : f1 = ω₀ ^ (e0 + 1) * τ1' ^ 5 := by
        rw [hτ1_eq, mul_assoc, hτ1'_pow]; push_cast; ring
      have h4 : f4 = ω₀ ^ (e0 + 1) * τ4' ^ 5 := by
        rw [hτ4_eq, mul_assoc, hτ4'_pow]; push_cast; ring
      rw [h1, h4] at h14
      have h5 : IsCoprime (τ1' ^ 5) (τ4' ^ 5) := h14.of_mul_left_right.of_mul_right_right
      obtain ⟨u1, u2, hu12⟩ := h5
      exact ⟨u1 * τ1' ^ 4, u2 * τ4' ^ 4, by linear_combination hu12⟩
    have hnew_ne : τ1' ≠ τ4' := by
      intro heq_τ
      apply hf14_ne
      have h1 : f1 = ω₀ ^ (e0 + 1) * τ1' ^ 5 := by
        rw [hτ1_eq, mul_assoc, hτ1'_pow]; push_cast; ring
      have h4 : f4 = ω₀ ^ (e0 + 1) * τ4' ^ 5 := by
        rw [hτ4_eq, mul_assoc, hτ4'_pow]; push_cast; ring
      rw [h1, h4, heq_τ]
    have hnew_z0 : -τ0 ≠ 0 := by
      intro h0
      have hτ00 : τ0 = 0 := neg_eq_zero.mp h0
      have hf00 : f0 = 0 := by rw [hτ0_eq, hτ00]; ring
      rw [hf00, zero_mul, zero_mul, zero_mul, zero_mul] at hf_prod
      have ht50 : t ^ 5 = 0 := mul_left_cancel₀ h2ne_R (by rw [mul_zero]; exact hf_prod.symm)
      exact ht0 ((pow_eq_zero_iff (show 5 ≠ 0 by norm_num)).mp ht50)
    have hnorm_lt : (-τ0).norm.natAbs < z.norm.natAbs := by
      have hω_n : ω₀.norm.natAbs = 1 := by decide
      set P : R := f1 * f2 * f3 * f4
      have hprod_n : τ0.norm.natAbs ^ 5 * P.norm.natAbs = t.norm.natAbs ^ 5 := by
        have hcancel : ω₀ ^ e0 * τ0 ^ 5 * P = t ^ 5 := by
          apply mul_left_cancel₀ h2ne_R
          calc 2 * (ω₀ ^ e0 * τ0 ^ 5 * P)
              = ((2 : ℤ) : R) * ω₀ ^ e0 * τ0 ^ 5 * f1 * f2 * f3 * f4 := by dsimp [P]; push_cast; ring
            _ = f0 * f1 * f2 * f3 * f4 := by rw [← hτ0_eq]
            _ = 2 * t ^ 5 := hf_prod
        have hn := congr_arg (fun w : R => w.norm.natAbs) hcancel
        simp only [map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hω_n, one_pow, one_mul] at hn
        exact hn
      have ht_pos : 0 < t.norm.natAbs := Int.natAbs_pos.mpr (fun h => ht0 (R_norm_eq_zero h))
      have hf14_pos : 1 ≤ P.norm.natAbs := by
        by_contra h0
        have h0' : P.norm.natAbs = 0 := by omega
        rw [h0', mul_zero] at hprod_n
        have : 0 < t.norm.natAbs ^ 5 := pow_pos ht_pos 5
        omega
      have hτ0_le_t : τ0.norm.natAbs ≤ t.norm.natAbs := by
        by_contra hgt
        have hlt : t.norm.natAbs < τ0.norm.natAbs := by omega
        have hpow_lt : t.norm.natAbs ^ 5 < τ0.norm.natAbs ^ 5 := Nat.pow_lt_pow_left hlt (by norm_num)
        have hle : τ0.norm.natAbs ^ 5 ≤ τ0.norm.natAbs ^ 5 * P.norm.natAbs :=
          Nat.le_mul_of_pos_right _ hf14_pos
        omega
      rw [QuadraticAlgebra.norm_neg]
      omega
    exact ⟨τ1', τ4', -τ0, hnew_eq, hnew_cop, hnew_ne, hnew_z0, hτ0_neg_ns5, hnorm_lt⟩
  · exfalso
    exact no_fermat5_R hτ2'_ns5 hτ3'_ns5 hτ0_ns5 (by push_cast at hrel23; simpa using hrel23)
  · exfalso
    exact no_fermat5_R hτ1'_ns5 hτ4'_ns5 hτ0_neg_ns5 (by push_cast at hrel14; simpa using hrel14)
  · exfalso
    exact no_fermat5_R hτ1'_ns5 hτ4'_ns5 hτ0_neg_ns5 (by push_cast at hrel14; simpa using hrel14)
  · exfalso
    exact no_fermat5_R hτ2'_ns5 hτ3'_ns5 hτ0_ns5 (by push_cast at hrel23; simpa using hrel23)

theorem no_sol_ZPhi_aux : ∀ n : ℕ, ∀ x y z : R, z.norm.natAbs = n →
    x ^ 5 + y ^ 5 = 2 * z ^ 5 → IsCoprime x y → x ≠ y → z ≠ 0 → ¬ sqrt5 ∣ z → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn heq hcop hxy hz0 hz5
    obtain ⟨x', y', z', heq', hcop', hxy', hz0', hz5', hlt⟩ :=
      descent_step_R heq hcop hxy hz0 hz5
    exact ih z'.norm.natAbs (hn ▸ hlt) x' y' z' rfl heq' hcop' hxy' hz0' hz5'

/- ## Section 7: Assembling the Full Proof of `H1` -/

theorem h1_aux : ∀ n : ℕ, ∀ x y z : ℤ, z.natAbs = n →
    x ^ 5 + y ^ 5 = 2 * z ^ 5 → x ≠ y → z ≠ 0 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hn heq hxy hz0
    by_cases hcop : IsCoprime x y
    · by_cases h5z : (5 : ℤ) ∣ z
      · obtain ⟨a, c, Z0, hZ0_ne, hZ0_10, hz_eq⟩ := strip_two_five _ z rfl hz0
        have hc_pos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with rfl | hpos
          · exfalso
            rw [hz_eq, pow_zero, mul_one] at h5z
            have h2a_5 : IsCoprime (2 ^ a : ℤ) 5 := (show IsCoprime (2 : ℤ) 5 from ⟨-2, 1, by ring⟩).pow_left
            have h5Z0 : (5 : ℤ) ∣ Z0 := h2a_5.symm.dvd_of_dvd_mul_left h5z
            have hZ0_5 : IsCoprime Z0 5 := by
              have : (10 : ℤ) = 2 * 5 := by norm_num
              rw [this] at hZ0_10
              exact hZ0_10.of_mul_right_right
            exact not_isUnit_five (hZ0_5.isUnit_of_dvd' h5Z0 dvd_rfl)
          · exact hpos
        apply no_sol_case2 (x := x) (y := y) (Z := Z0) (m := 5 * a + 1) (n := 5 * c)
          (by omega) (by omega) hcop hZ0_10 hZ0_ne
        calc x ^ 5 + y ^ 5 = 2 * z ^ 5 := heq
          _ = 2 * (2 ^ a * 5 ^ c * Z0) ^ 5 := by rw [hz_eq]
          _ = 2 ^ (5 * a + 1) * 5 ^ (5 * c) * Z0 ^ 5 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a 5, Nat.mul_comm c 5, pow_add]
              ring
      · apply no_sol_ZPhi_aux ((z : R).norm.natAbs) (x : R) (y : R) (z : R) rfl
        · exact_mod_cast heq
        · exact hcop.map (Int.castRingHom R)
        · intro h; exact hxy (by have := congr_arg QuadraticAlgebra.re h; simpa using this)
        · intro h; exact hz0 (by have := congr_arg QuadraticAlgebra.re h; simpa using this)
        · rw [sqrt5_dvd_iff, tr2_intCast]
          intro hd
          rcases Int.Prime.dvd_mul' Nat.prime_five hd with h2 | h5
          · norm_num at h2
          · exact h5z h5
    · have hgcd_ne1 : Int.gcd x y ≠ 1 := fun h1 => hcop (Int.isCoprime_iff_gcd_eq_one.mpr h1)
      have hgcd_ne0 : Int.gcd x y ≠ 0 := by
        intro h0
        have hx0 : x = 0 := (Int.gcd_eq_zero_iff.mp h0).1
        have hy0 : y = 0 := (Int.gcd_eq_zero_iff.mp h0).2
        exact hxy (by omega)
      let p : ℕ := (Int.gcd x y).minFac
      have hp : Nat.Prime p := Nat.minFac_prime hgcd_ne1
      have hpx : (p : ℤ) ∣ x := dvd_trans (Int.ofNat_dvd.mpr (Nat.minFac_dvd _)) (Int.gcd_dvd_left x y)
      have hpy : (p : ℤ) ∣ y := dvd_trans (Int.ofNat_dvd.mpr (Nat.minFac_dvd _)) (Int.gcd_dvd_right x y)
      obtain ⟨x1, hx1⟩ := hpx
      obtain ⟨y1, hy1⟩ := hpy
      have hpz : (p : ℤ) ∣ z := by
        have hp5_dvd : ((p : ℤ) ^ 5) ∣ 2 * z ^ 5 := by
          refine ⟨x1 ^ 5 + y1 ^ 5, ?_⟩
          rw [hx1, hy1] at heq
          linear_combination -heq
        by_cases hp2 : p = 2
        · rw [hp2] at hp5_dvd
          obtain ⟨k, hk⟩ := hp5_dvd
          push_cast at hk
          have hz5_2 : (2 : ℤ) ∣ z ^ 5 := ⟨8 * k, by linarith⟩
          rw [hp2]
          exact Int.Prime.dvd_pow' Nat.prime_two hz5_2
        · have hcop_p2 : IsCoprime ((p : ℤ) ^ 5) 2 := by
            have hp_odd : Odd p := hp.odd_of_ne_two hp2
            exact (isCoprime_two_of_odd (by obtain ⟨k, hk⟩ := hp_odd; exact ⟨(k : ℤ), by omega⟩)).pow_left
          have hp_z5 : (p : ℤ) ∣ z ^ 5 := dvd_trans (dvd_pow_self (p : ℤ) (by norm_num))
            (hcop_p2.dvd_of_dvd_mul_left hp5_dvd)
          exact Int.Prime.dvd_pow' hp hp_z5
      obtain ⟨z1, hz1⟩ := hpz
      have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hz1_ne : z1 ≠ 0 := fun h0 => hz0 (by rw [hz1, h0, mul_zero])
      have hxy1 : x1 ≠ y1 := fun h => hxy (by rw [hx1, hy1, h])
      have heq1 : x1 ^ 5 + y1 ^ 5 = 2 * z1 ^ 5 := by
        apply mul_left_cancel₀ (pow_ne_zero 5 hp_ne)
        rw [hx1, hy1, hz1] at heq
        linear_combination heq
      have hlt : z1.natAbs < n := by
        rw [← hn, hz1, Int.natAbs_mul, Int.natAbs_natCast]
        have hz1_pos : 0 < z1.natAbs := Int.natAbs_pos.mpr hz1_ne
        have hp_gt : 1 < p := hp.one_lt
        nlinarith
      exact ih z1.natAbs hlt x1 y1 z1 rfl heq1 hxy1 hz1_ne

end OMA672H1

theorem OMA.solution : OMA.R_Erdos672_erdos_672_variants_oblath_R1_H4_R1.H1 := by
  intro x y z heq
  by_cases hxy : x = y
  · exact Or.inl hxy
  · by_cases hz : z = 0
    · exact Or.inr hz
    · exact False.elim (OMA672H1.h1_aux z.natAbs x y z rfl heq hxy hz)
