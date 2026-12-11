import OMAReductions.R_Andrica_andrica_conjecture_R3

/- Truncated subtraction always gives the upper bound we need, even without p < q. -/
theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  let g := q - p - 1
  have a : (g : ℝ) ^ 2 < 4 * p := by exact_mod_cast (show g ^ 2 < 4 * p from h n)
  have b : (q : ℝ) ≤ p + 1 + (g : ℝ) := by norm_cast; unfold g; omega
  rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by positivity)]
  linarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p),
    Real.lt_sqrt_of_sq_lt (show ((g : ℝ) / 2) ^ 2 < p by linarith)]
