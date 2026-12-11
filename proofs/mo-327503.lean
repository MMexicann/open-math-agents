import OMAStatements.S_mo_327503

open OMA.S_mo_327503 Matrix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-327503.lean#L5-L30 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_327503.main := by
  intro n m sizes lengths ev A V W hVW hWV hA
  -- Conjugation changes only the eigenvalues on the diagonal.
  have jconj : (jordan lengths ev).map (starRingEnd ℂ) =
      jordan lengths (fun i => star (ev i)) := by
    ext p q
    simp only [Matrix.map_apply, jordan]
    split_ifs <;> simp
  -- Reindex the Jordan block by the identity so the middle indices match.
  dsimp only
  rw [← jconj, ← submatrix_id_id (fromBlocks _ _ _ _), ← Equiv.coe_refl]
  simp only [submatrix_mul_equiv]
  simp [paired, fromBlocks_multiply, ← Matrix.map_mul, hVW, hWV, hA]
