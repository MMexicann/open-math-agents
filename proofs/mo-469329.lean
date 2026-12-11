import OMAStatements.S_mo_469329

-- Credit: @MMexicann
-- Combine the logarithm and reciprocal estimates from the earlier proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-469329.lean#L17-L40 (via LTS Wiki)
open OMA.S_mo_469329 Real in
theorem OMA.solution : type_of% @OMA.S_mo_469329.main := by
  refine ⟨1 / 2, by norm_num, 1, fun T hT => ?_⟩
  have H (n : ℕ) : 0 < seq T n ∧ log (seq T n) + (seq T n)⁻¹ + n ≤
      -log T + T + 2 * ∑ r ∈ Finset.range n, seq T r := by
    induction n with
    | zero => simp [seq, one_div, show 0 < T from hT]
    | succ n ih =>
      obtain ⟨h, ih⟩ := ih
      have hp : 0 < 1 + seq T n := by positivity
      rw [show seq T (n + 1) = seq T n * (1 + seq T n) by rw [seq]; ring,
        log_mul h.ne' hp.ne', Finset.sum_range_succ, Nat.cast_succ]
      refine ⟨by positivity, ?_⟩
      have : (seq T n * (1 + seq T n))⁻¹ ≤ (seq T n)⁻¹ - 1 + seq T n := by
        field_simp
        nlinarith [pow_pos h 3]
      linarith [log_le_sub_one_of_pos hp]
  linarith [(H T).2, one_sub_inv_le_log_of_pos (H T).1]
