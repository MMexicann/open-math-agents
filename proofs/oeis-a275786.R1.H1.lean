import OMAReductions.R_oeis_a275786_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a275786.R1.H1.lean#L7-L13 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a275786_R1.H1 := by
  unfold OMA.R_oeis_a275786_R1.H1
  decide +kernel
