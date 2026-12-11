import OMAStatements.S_oeis_a029795

/- Use the excluded numbers 2 * 10^j as in the previous proof by titoreinaldo.
The proposed formula already forces a nonzero term, so we need no infinitude lemma. -/
open OMA.S_oeis_a029795

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029795.main) := by
  rintro ⟨m, N, h⟩
  let j := m + N
  let k := 10 ^ j * 2
  have hk : m + N < k := by
    have := Nat.lt_pow_self (by decide : 1 < 10) (n := j)
    change j < 10 ^ j * 2
    omega
  have e : a (k - m) = k := by rw [h _ (by omega), Nat.add_sub_of_le (by omega)]
  have t : P (a (k - m)) := Nat.nth_mem_of_ne_zero (show a (k - m) ≠ 0 by omega)
  rw [e] at t
  unfold P k at t
  rw [mul_pow, ← pow_mul, Nat.digits_base_pow_mul (by decide) (by decide),
    Nat.digits_base_pow_mul (by decide) (by decide)] at t
  rw [show (2 : ℕ) ^ 3 = 8 by decide, Nat.digits_of_lt 10 2 (by decide) (by decide),
    Nat.digits_of_lt 10 8 (by decide) (by decide)] at t
  have := congrArg (fun s : Finset ℕ => 2 ∈ s) t
  simp [List.mem_replicate] at this
