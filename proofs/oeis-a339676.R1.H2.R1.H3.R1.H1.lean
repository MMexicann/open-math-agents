import OMAReductions.R_oeis_a339676_R1_H2_R1_H3_R1

-- Original proof by @StarExplorerWorldDestroyer.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a339676.R1.H2.R1.H3.R1.H1.lean#L6-L19 (via LTS Wiki)
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H3_R1.H1 := by
  intro n k hn hn' hk hk'
  interval_cases n <;> interval_cases k <;>
    (unfold OMA.S_oeis_a339676.IsPalindrome; decide +kernel)
