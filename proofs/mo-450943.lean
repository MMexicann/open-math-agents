import OMAStatements.S_mo_450943

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-450943.lean#L4-L15 (via LTS Wiki)
-- Grechuk's family for part (b), https://mathoverflow.net/questions/450943
-- Shorter proof by @MMexicann. Write the multiplier as the negative of a
-- positive integer polynomial so both side conditions follow directly.
theorem OMA.solution : type_of% @OMA.S_mo_450943.main := by
  let u (n : ℕ) : ℤ := 64 * n + 13
  let f (n : ℕ) : ℤ × ℤ := (9 * u n ^ 4 + 8 * u n, 27 * u n ^ 6 + 36 * u n ^ 3 + 8)
  have h : StrictMono (Prod.fst ∘ f) := fun _ _ _ => by dsimp [f, u]; gcongr
  refine Set.infinite_of_injective_forall_mem h.injective.of_comp fun n =>
    ⟨?_, -(((110592 * (n : ℤ) + 67392) * n + 13689) * n + 927), neg_ne_zero.mpr (by positivity), ?_⟩
  · exact ne_of_gt (neg_one_lt_zero.trans_le (by dsimp [f, u]; positivity))
  · dsimp [f, u]
    ring
