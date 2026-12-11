import OMAReductions.R_oeis_a128508_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a128508.R1.H1.lean#L7-L18 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a128508_R1.H1 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro p _ ⟨x, _, h, _⟩
  have := Nat.Partition.le_of_mem_parts h
  omega
