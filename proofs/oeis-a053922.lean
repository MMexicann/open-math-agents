import OMAStatements.S_oeis_a053922

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a053922.lean#L7-L28 (via LTS Wiki)
-- Harvey P. Dale’s conjecture, using Zhao Hui Du’s square pattern.
-- The two repeated digit blocks are multiples of the same repunit R.
open List Nat OMA.S_oeis_a053922

theorem OMA.solution : type_of% @OMA.S_oeis_a053922.main := by
  intro n d hd
  have h (k d : ℕ) : ofDigits 10 (replicate k d) * 9 + d = d * 10 ^ k := by
    induction k <;> simp [replicate_succ, ofDigits_cons, pow_succ]
    linarith
  let R := (10 ^ n - 1) / 9
  have E : 10 ^ n = 9 * R + 1 := by have := h n 1; omega
  have H (d : ℕ) : ofDigits 10 (replicate n d) = d * R := by
    have t := h n d
    rw [E] at t
    linarith
  have e : sixesEight n ^ 2 = ofDigits 10 (4 :: (replicate n 2 ++ 6 :: replicate n 4)) := by
    simp only [sixesEight, ofDigits_cons, ofDigits_append, length_replicate, H, E,
      show (9 * R + 1 - 1) / 9 = R by omega]
    ring
  rw [e, digits_ofDigits 10 (by decide)] at hd
  · simp at hd; omega
  · intro x hx; simp at hx; omega
  · intro h
    have := getLast_mem h
    simp only [mem_cons, mem_append, mem_replicate] at this
    omega
