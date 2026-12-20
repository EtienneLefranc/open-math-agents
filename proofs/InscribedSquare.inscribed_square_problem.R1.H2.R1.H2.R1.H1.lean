import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1

-- Step InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction InscribedSquare.inscribed_square_problem.R1.H2.R1.H2.R1
-- Credit: @EtienneLefranc

private lemma norm_le_sum_abs (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ≤ |x 0| + |x 1| := by
  have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  have hnonneg : 0 ≤ |x 0| + |x 1| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg x, hnonneg]

private lemma abs_round_mul_sub (x h : ℝ) (hh : 0 < h) :
    |((round (x / h) : ℤ) : ℝ) * h - x| ≤ h / 2 := by
  have hr : |x / h - (round (x / h) : ℝ)| ≤ 1 / 2 := abs_sub_round (x / h)
  have heq : ((round (x / h) : ℤ) : ℝ) * h - x = -((x / h - (round (x / h) : ℝ)) * h) := by
    field_simp [hh.ne']
    ring
  rw [heq, abs_neg, abs_mul, abs_of_pos hh]
  nlinarith

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1_H2_R1.H1 := by
  intro S ρ hρ happrox
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ρ)
  have hK_le : 1 / ((K : ℝ) + 1) ≤ ρ / 2 := by
    have hK_mul : 2 < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨K, fun N => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * ((N : ℝ) + 1)) (2 / ρ))
  let h : ℝ := 1 / ((m : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hmesh : 4 * h ≤ 1 / ((N : ℝ) + 1) := by
    have hm1 : 4 * ((N : ℝ) + 1) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    dsimp only [h]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hh_le : h ≤ ρ / 2 := by
    have hm2 : 2 / ρ < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have hm_mul : 2 < (m : ℝ) * ρ := (div_lt_iff₀ hρ).mp hm2
    dsimp only [h]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨a, b, hb_norm, ⟨y₀, hy₀S, hy₀⟩, ⟨y₁, hy₁S, hy₁⟩, ⟨y₂, hy₂S, hy₂⟩, ⟨y₃, hy₃S, hy₃⟩⟩ :=
    happrox (h / 2) (by linarith)
  let i : ℤ := round (a 0 / h)
  let j : ℤ := round (a 1 / h)
  let u : ℤ := round (b 0 / h)
  let v : ℤ := round (b 1 / h)
  refine ⟨m, i, j, u, v, ?_⟩
  dsimp only
  set grid : ℤ → ℤ → EuclideanSpace ℝ (Fin 2) := fun s t => !₂[(s : ℝ) * h, (t : ℝ) * h]
  set a' : EuclideanSpace ℝ (Fin 2) := grid i j
  set b' : EuclideanSpace ℝ (Fin 2) := grid u v
  set d' : EuclideanSpace ℝ (Fin 2) := grid (-v) u
  set d₀ : EuclideanSpace ℝ (Fin 2) := !₂[-b 1, b 0]
  have ha' : ‖a' - a‖ ≤ h := by
    have h0 : |a' 0 - a 0| ≤ h / 2 := abs_round_mul_sub (a 0) h hh_pos
    have h1 : |a' 1 - a 1| ≤ h / 2 := abs_round_mul_sub (a 1) h hh_pos
    have hnorm := norm_le_sum_abs (a' - a)
    simp only [PiLp.sub_apply] at hnorm
    linarith
  have hb' : ‖b' - b‖ ≤ h := by
    have h0 : |b' 0 - b 0| ≤ h / 2 := abs_round_mul_sub (b 0) h hh_pos
    have h1 : |b' 1 - b 1| ≤ h / 2 := abs_round_mul_sub (b 1) h hh_pos
    have hnorm := norm_le_sum_abs (b' - b)
    simp only [PiLp.sub_apply] at hnorm
    linarith
  have hd' : ‖d' - d₀‖ ≤ h := by
    have h0 : |d' 0 - d₀ 0| ≤ h / 2 := by
      have hv : |((v : ℤ) : ℝ) * h - b 1| ≤ h / 2 := abs_round_mul_sub (b 1) h hh_pos
      have heq : d' 0 - d₀ 0 = -(((v : ℤ) : ℝ) * h - b 1) := by
        simp only [d', d₀, grid, Matrix.cons_val_zero, Int.cast_neg]
        ring
      rw [heq, abs_neg]
      exact hv
    have h1 : |d' 1 - d₀ 1| ≤ h / 2 := by
      have hu : |((u : ℤ) : ℝ) * h - b 0| ≤ h / 2 := abs_round_mul_sub (b 0) h hh_pos
      have heq : d' 1 - d₀ 1 = ((u : ℤ) : ℝ) * h - b 0 := by
        simp only [d', d₀, grid, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [heq]
      exact hu
    have hnorm := norm_le_sum_abs (d' - d₀)
    simp only [PiLp.sub_apply] at hnorm
    linarith
  refine ⟨hmesh, ?_, ?_⟩
  · have hdist01 : dist a' (a' + b') = ‖b'‖ := by
      rw [dist_eq_norm]
      have heq : a' - (a' + b') = -b' := by abel
      rw [heq, norm_neg]
    have hb_tri : ‖b‖ ≤ ‖b'‖ + ‖b' - b‖ := by
      calc ‖b‖ = ‖b' + -(b' - b)‖ := by congr 1; abel
        _ ≤ ‖b'‖ + ‖-(b' - b)‖ := norm_add_le _ _
        _ = ‖b'‖ + ‖b' - b‖ := by rw [norm_neg]
    change 1 / ((K : ℝ) + 1) ≤ dist a' (a' + b')
    linarith
  · intro k
    fin_cases k
    · change ∃ y ∈ S, dist a' y ≤ 4 * h
      refine ⟨y₀, hy₀S, ?_⟩
      calc dist a' y₀ ≤ dist a' a + dist a y₀ := dist_triangle a' a y₀
        _ = ‖a' - a‖ + dist a y₀ := by rw [dist_eq_norm]
        _ ≤ h + h / 2 := by linarith
        _ ≤ 4 * h := by linarith
    · change ∃ y ∈ S, dist (a' + b') y ≤ 4 * h
      refine ⟨y₁, hy₁S, ?_⟩
      have h1 : dist (a' + b') (a + b) ≤ 2 * h := by
        rw [dist_eq_norm]
        calc ‖(a' + b') - (a + b)‖ = ‖(a' - a) + (b' - b)‖ := by congr 1; abel
          _ ≤ ‖a' - a‖ + ‖b' - b‖ := norm_add_le _ _
          _ ≤ 2 * h := by linarith
      calc dist (a' + b') y₁ ≤ dist (a' + b') (a + b) + dist (a + b) y₁ := dist_triangle _ _ _
        _ ≤ 2 * h + h / 2 := by linarith
        _ ≤ 4 * h := by linarith
    · change ∃ y ∈ S, dist (a' + b' + d') y ≤ 4 * h
      refine ⟨y₂, hy₂S, ?_⟩
      have h2 : dist (a' + b' + d') (a + b + d₀) ≤ 3 * h := by
        rw [dist_eq_norm]
        calc ‖(a' + b' + d') - (a + b + d₀)‖ = ‖(a' - a) + (b' - b) + (d' - d₀)‖ := by
              congr 1; abel
          _ ≤ ‖(a' - a) + (b' - b)‖ + ‖d' - d₀‖ := norm_add_le _ _
          _ ≤ (‖a' - a‖ + ‖b' - b‖) + ‖d' - d₀‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * h := by linarith
      calc dist (a' + b' + d') y₂ ≤ dist (a' + b' + d') (a + b + d₀) + dist (a + b + d₀) y₂ :=
            dist_triangle _ _ _
        _ ≤ 3 * h + h / 2 := by linarith
        _ ≤ 4 * h := by linarith
    · change ∃ y ∈ S, dist (a' + d') y ≤ 4 * h
      refine ⟨y₃, hy₃S, ?_⟩
      have h3 : dist (a' + d') (a + d₀) ≤ 2 * h := by
        rw [dist_eq_norm]
        calc ‖(a' + d') - (a + d₀)‖ = ‖(a' - a) + (d' - d₀)‖ := by congr 1; abel
          _ ≤ ‖a' - a‖ + ‖d' - d₀‖ := norm_add_le _ _
          _ ≤ 2 * h := by linarith
      calc dist (a' + d') y₃ ≤ dist (a' + d') (a + d₀) + dist (a + d₀) y₃ := dist_triangle _ _ _
        _ ≤ 2 * h + h / 2 := by linarith
        _ ≤ 4 * h := by linarith
