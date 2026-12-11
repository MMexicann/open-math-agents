import OMAReductions.R_oeis_a159715_R1

open OMA.S_oeis_a159715 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a159715.R1.H1.lean#L8-L29 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a159715_R1.H1 := by
  have hL : ((1 : ℚ⟦X⟧) - 3 * X) ^ 2 = 1 - X ^ 1 * C (6 : ℚ) + X ^ 2 * C (9 : ℚ) := by
    simp only [map_ofNat]
    ring
  have hR : (2 : ℚ⟦X⟧) * X ^ 2 * (2 - 3 * X) = X ^ 2 * C (4 : ℚ) - X ^ 3 * C (6 : ℚ) := by
    simp only [map_ofNat]
    ring
  unfold OMA.R_oeis_a159715_R1.H1
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : n ≤ 3
  · interval_cases n <;> norm_num [a]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [a, if_pos, if_neg, Nat.reduceSubDiff]
  push_cast
  ring
