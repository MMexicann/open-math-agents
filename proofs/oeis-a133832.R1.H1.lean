import OMAReductions.R_oeis_a133832_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a133832.R1.H1.lean#L3-L13 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a133832_R1.H1 := by
  intro n hn h8
  refine ⟨[2, 3, 5, 13, 6, 7, 9, 9][n - 1]!, ?_⟩
  interval_cases n <;> norm_num
