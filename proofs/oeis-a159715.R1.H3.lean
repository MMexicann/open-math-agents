import OMAReductions.R_oeis_a159715_R1

open OMA.S_oeis_a159715

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a159715.R1.H3.lean#L7-L14 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a159715_R1.H3 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp (disch := omega) only [a, if_neg, Nat.reduceSubDiff]
  push_cast
  ring
