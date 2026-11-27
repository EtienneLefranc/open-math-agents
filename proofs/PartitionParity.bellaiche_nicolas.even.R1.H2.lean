import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R1

-- Step PartitionParity.bellaiche_nicolas.even.R1.H2: hypothesis H2 of reduction PartitionParity.bellaiche_nicolas.even.R1
-- Credit: @EtienneLefranc
-- H2 := ∀ (c : ℝ) (F : ℝ → ℝ), 0 < c →   (∀ x : ℝ, 1 < x → c * Real.sqrt x * Real.log (Real.log x) ≤ F x) →   (fun X : ℝ ↦ Real.sqrt X * Real.log (Real.log X)) =O[atTop] F

open Filter Asymptotics

/-- For `x ≥ 3`, `log (log x) ≥ 0`, since `log x ≥ 1` as `3 ≥ exp 1`. -/
theorem OMA_H2_loglog_nonneg (x : ℝ) (hx : 3 ≤ x) : 0 ≤ Real.log (Real.log x) := by
  apply Real.log_nonneg
  have he : Real.exp 1 ≤ x := le_trans (le_of_lt Real.exp_one_lt_three) hx
  have h0 : 0 < x := by linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R1.H2 := by
  intro c F hc hF
  apply IsBigO.of_bound (1 / c)
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hll := OMA_H2_loglog_nonneg x hx
  have hg : 0 ≤ Real.sqrt x * Real.log (Real.log x) :=
    mul_nonneg (Real.sqrt_nonneg x) hll
  have hb := hF x (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg]
  have hFx : c * (Real.sqrt x * Real.log (Real.log x)) ≤ |F x| := by
    rw [← mul_assoc]; exact le_trans hb (le_abs_self _)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc]
  linarith
