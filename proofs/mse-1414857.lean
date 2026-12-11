import OMAStatements.S_mse_1414857

-- Credit: @MMexicann
-- Counterexample by davidlowryduda and r.e.s., formalized by xor2k.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mse-1414857.lean#L7-L18 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mse_1414857.main := by
  rintro ⟨t, h, -, g⟩
  unfold OMA.S_mse_1414857.circDist at h g
  -- Adding the first displacement three times gives an integral number of turns.
  set a := 1 * t - 2 * t
  rw [show 1 * t - 4 * t = a + a + a by unfold a; ring] at g
  grind [Int.fract_add_eq_or]
