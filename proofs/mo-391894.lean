import OMAStatements.S_mo_391894

-- Shorter proof by @MMexicann.
-- The invariant and parametrization follow the original Pell construction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-391894.lean#L8-L12 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-391894.lean#L37-L39 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_391894.main := by
  have P (n : ℕ) : ∃ x y : ℕ, n < x ∧ y^2 = 7*x^2 + 10*x + 7 := by
    induction n with
    | zero => exact ⟨3, 10, by decide⟩
    | succ n ih =>
      obtain ⟨x,y,t,e⟩ := ih
      exact ⟨8*x+3*y+5, 21*x+8*y+15, by omega, by nlinarith only [e]⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨x,y,t,e⟩ := P n
  refine ⟨5*x^2+7*x+5, ⟨by omega, x, y, ?_, Or.inl (by nlinarith)⟩, by omega⟩
  rw [show y^4 = (y^2)^2 by ring, e]
  ring
