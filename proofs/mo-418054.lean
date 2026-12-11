import OMAStatements.S_mo_418054

open OMA.S_mo_418054

-- The earlier counterexample uses one root in a rank-one lattice.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-418054.lean#L5-L31 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418054.main) := by
  intro h
  -- With no simple roots the compatibility equations impose no rank constraint.
  let C : Cartan PEmpty := by
    refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> intro i <;> cases i
  let D (n : ℕ) : Datum C := ⟨n, .ofIsEmpty, .ofIsEmpty, fun i => nomatch i⟩
  obtain ⟨f, _⟩ := h PEmpty C (D 1) (D 0)
  -- The rank-zero lattice is a singleton, so such a map cannot be injective.
  change (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 0 → ℤ) at f
  exact (one_ne_zero : (1 : Fin 1 → ℤ) ≠ 0) (f.injective (Subsingleton.elim _ _))
