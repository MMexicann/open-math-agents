import OMAStatements.S_oeis_a264866

-- Original Lean proof by @asieke.
-- Previous shortening by @hubertgabrys.

theorem OMA.solution : type_of% @OMA.S_oeis_a264866.main := by
  apply Set.infinite_of_not_bddAbove
  refine not_bddAbove_iff.mpr fun N => ?_
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * N)
  let x := Nat.log 2 p
  let y := p - 2 ^ x
  have hlo : 2 ^ x ≤ p := Nat.pow_log_le_self 2 hprime.ne_zero
  have hhi : p < 2 ^ x * 2 := by
    simpa [x, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  let f (i : ℕ) := 2 ^ (x + i) + (y - i)
  let j := Nat.findGreatest (fun i => (f i).Prime) y
  have hj : j ≤ y := Nat.findGreatest_le y
  have hjPrime : (f j).Prime := Nat.findGreatest_spec (P := fun i => (f i).Prime) (Nat.zero_le y)
    (by simpa [f, y, Nat.add_sub_of_le hlo] using hprime)
  have hm : (2 : ℕ) ^ x ≤ 2 ^ (x + j) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  refine ⟨f j, ⟨hjPrime, x + j, y - j, rfl, ?_, ?_⟩, ?_⟩
  · change p - 2 ^ x - j < 2 ^ (x + j)
    omega
  · intro a ha hle h
    have : j + a ≤ j := Nat.le_findGreatest (by omega)
      (show (f (j + a)).Prime by simpa [f, Nat.add_assoc, Nat.sub_sub] using h)
    omega
  · change N < 2 ^ (x + j) + (y - j)
    omega
