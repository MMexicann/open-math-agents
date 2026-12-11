import OMAReductions.R_oeis_a188571_R1

open OMA.S_oeis_a188571

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a188571.R1.H2.lean#L8-L14 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a188571_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [Nat.reduceSubDiff, a, quadPow, quadStep]
  ring
