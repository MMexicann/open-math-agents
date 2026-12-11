import OMAStatements.S_oeis_a237930

-- A237930. Shorter proof by @MMexicann using the Jacobi symbol directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/oeis-a237930.lean#L25-L44 (via LTS Wiki)

open OMA.S_oeis_a237930 jacobiSym

theorem OMA.solution : type_of% @OMA.S_oeis_a237930.main := by
  intro n p hp hd hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  have ho := hp.odd_of_ne_two (by omega)
  have h : 7 * 3 ^ n ≡ 1 [MOD p] := by
    rw [show 7 * 3 ^ n = 2 * a n + 1 by
      have : Odd ((3 : ℕ) ^ n) := (show Odd (3 : ℕ) by decide).pow
      rw [Nat.odd_iff] at this
      rw [a, pow_succ]
      omega]
    exact (Nat.modEq_zero_iff_dvd.mpr (hd.mul_left 2)).add_right 1
  have j := mod_left' (Int.natCast_modEq_iff.mpr h)
  push_cast at j
  -- The symbols of 7 and 3 have periods 28 and 12 on odd denominators.
  rw [mul_left, pow_left, one_left, mod_right 7 ho, mod_right 3 ho] at j
  change jacobiSym 7 (p % 28) * jacobiSym 3 (p % 12) ^ n = 1 at j
  rw [← Nat.mod_mod_of_dvd p (by decide : 28 ∣ 84),
    ← Nat.mod_mod_of_dvd p (by decide : 12 ∣ 84)] at j
  rcases hm with r | r | r | r | r | r <;> norm_num [r] at j
