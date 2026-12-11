import OMAStatements.S_mo_126621

-- Every selection of distinct rows is a Vandermonde matrix over the rationals.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-126621.lean#L4-L17 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_126621.main := by
  intro m n _
  refine ⟨fun i j => (i.val : ℚ) ^ j.val, fun rows => ?_⟩
  change (Matrix.vandermonde fun i => ((rows i).val : ℚ)).det ≠ 0
  exact Matrix.det_vandermonde_ne_zero_iff.mpr fun _ _ e =>
    rows.injective (Fin.ext (Nat.cast_injective e))
