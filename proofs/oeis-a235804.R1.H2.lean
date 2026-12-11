import OMAReductions.R_oeis_a235804_R1

open OMA.S_oeis_a235804 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a235804.R1.H2.lean#L7-L27 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a235804_R1.H2 := by
  intro k
  have h : ((1 : ℤ⟦X⟧) - 2 * X) * (1 - X) ^ 2 =
      1 - X ^ 1 * C (4 : ℤ) + X ^ 2 * C (5 : ℤ) - X ^ 3 * C (2 : ℤ) := by
    simp only [map_ofNat]
    ring
  rw [h]
  ext n
  conv_rhs => rw [map_add, map_sub, coeff_C, coeff_C_mul, coeff_X, coeff_C_mul, coeff_X_pow]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk]
  by_cases hn : n ≤ 2
  · interval_cases n <;> simp [A] <;> ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp (disch := omega) only [A, if_pos, if_neg, Nat.reduceSubDiff]
  push_cast
  ring
