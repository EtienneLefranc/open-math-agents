import OMAReductions.R_oeis_a292084_R2_H2_R1

-- Step oeis-a292084.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a292084.R2.H2.R1
-- Credit: @EtienneLefranc
-- H1 := ∀ n : ℕ, 1 < n → (3 * n - 2).Prime →   ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1.H1 := by
  intro n hn hp
  refine ⟨3 * n - 2, ⟨hp, 3, Nat.prime_three, by omega⟩, ?_⟩
  have hsq : 8 * n ≤ 4 * n ^ 2 := by nlinarith
  omega
