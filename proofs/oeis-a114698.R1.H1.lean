import OMAReductions.R_oeis_a114698_R1

open OMA.S_oeis_a114698 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a114698.R1.H1.lean#L8-L30 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a114698_R1.H1 := by
  have hL : ((1 : ℚ⟦X⟧) - X) ^ 2 = 1 - X ^ 1 * C (2 : ℚ) + X ^ 2 := by
    simp only [map_ofNat]
    ring
  have hR : (1 : ℚ⟦X⟧) + 16 * X + 3 * X ^ 2 =
      1 + X ^ 1 * C (16 : ℚ) + X ^ 2 * C (3 : ℚ) := by
    simp only [map_ofNat]
    ring
  unfold OMA.R_oeis_a114698_R1.H1
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
  by_cases h : n ≤ 2
  · interval_cases n <;> norm_num [a]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp (disch := omega) only [a, if_pos, if_neg, Nat.reduceSubDiff]
  push_cast
  ring
