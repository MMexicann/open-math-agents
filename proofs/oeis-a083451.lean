import OMAStatements.S_oeis_a083451

/- Appending a copy multiplies by at least n and adds a strictly positive term. -/
open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a083451.main := by
  intro n hn
  have h (k : ℕ) : 1 < k → n ^ k < ofDigits 10 (List.replicate k (digits 10 n)).flatten := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk
      rw [List.replicate_succ, List.flatten_cons, ofDigits_append, ofDigits_digits, pow_succ']
      refine lt_of_le_of_lt (Nat.mul_le_mul (lt_base_pow_length_digits (by decide)).le ?_)
        (Nat.lt_add_of_pos_left (by omega))
      by_cases e : k = 1
      · simp [e, ofDigits_digits]
      exact (ih (by omega)).le
  exact sub_pos.mpr (by exact_mod_cast h n hn)
