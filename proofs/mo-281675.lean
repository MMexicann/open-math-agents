import OMAStatements.S_mo_281675

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-281675.lean#L4-L24 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281675.main) := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hn : ∀ i j, 0 ≤ M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M]
  -- Swapping twice reaches each diagonal entry, once each off-diagonal entry.
  obtain ⟨G, u, p⟩ := h 2 M hn ((Matrix.isIrreducible_iff_exists_pow_pos hn).mpr (by
    intro i j
    refine ⟨if i = j then 2 else 1, ?_, ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> norm_num [M, sq, Matrix.mul_apply, Fin.sum_univ_two]))
  have t : 0 < (G * M * G⁻¹).trace := by
    rw [Matrix.trace, Fin.sum_univ_two]
    exact add_pos (p 0 0) (p 1 1)
  rw [Matrix.trace_conj u] at t
  simp [M, Matrix.trace, Fin.sum_univ_two] at t
