import OMAReductions.R_oeis_a114698_R1

open OMA.S_oeis_a114698

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a114698.R1.H2.lean#L7-L13 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a114698_R1.H2 := by
  intro k hk
  simp (disch := omega) only [a, if_neg]
  omega
