import OMAReductions.R_oeis_a235804_R1

open OMA.S_oeis_a235804 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a235804.R1.H1.lean#L7-L23 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a235804_R1.H1 := by
  intro n _
  have h : ((1 : ℤ⟦X⟧) - X) ^ 2 = 1 - X ^ 1 * C (2 : ℤ) + X ^ 2 := by
    simp only [map_ofNat]
    ring
  rw [h]
  ext k
  conv_rhs => rw [map_add, coeff_C, coeff_C_mul, coeff_X]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C,
    coeff_mul_X_pow', coeff_mk]
  by_cases hk : k ≤ 1
  · interval_cases k <;> simp [A] <;> ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  simp (disch := omega) only [A, if_pos, if_neg, Nat.reduceSubDiff]
  push_cast
  ring
