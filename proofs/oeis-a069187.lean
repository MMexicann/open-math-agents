import OMAStatements.S_oeis_a069187

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a069187.lean#L3-L8 (via LTS Wiki)
-- At n = 1, the proposed positive index would make two consecutive factors both equal to 1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069187.main) := by
  intro h
  obtain ⟨m, -, -, e⟩ := (h 1 (by decide)).1 ⟨1, 1, squarefree_one, rfl, rfl⟩
  have := mul_eq_one.mp e.symm
  omega
