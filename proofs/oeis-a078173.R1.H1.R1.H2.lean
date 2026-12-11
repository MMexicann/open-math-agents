import OMAReductions.R_oeis_a078173_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a078173.R1.H1.R1.H2.lean#L7-L21 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a078173_R1_H1_R1.H2 := by
  rintro n hn t ⟨r, s, hr, hrs, _, h⟩
  have hlt : n < r * s := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_right t hle]
  have hs : r + s ≤ r * s + 1 := by nlinarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  rw [hk] at hs h
  by_contra! ht
  -- The excess k contributes at least as much to the left side as to the right.
  nlinarith [Nat.mul_le_mul_right k (show n ≤ t by nlinarith), Nat.mul_le_mul_left n hs]
