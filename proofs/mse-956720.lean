import OMAStatements.S_mse_956720

-- Credit: @MMexicann
-- The decimal blocks follow the earlier proof's choice of cutoffs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mse-956720.lean#L36-L49 (via LTS Wiki)
open Nat in
theorem OMA.solution : type_of% @OMA.S_mse_956720.main := by
  rintro ⟨n, hs⟩
  obtain ⟨m, ⟨-, hm⟩, h⟩ := hs.exists_gt (4 ^ (n + 1))
  suffices ∀ r x : ℕ, 2 ^ 4 ^ r ∣ x → ¬ 5 ∣ x → r ≤ (digits 10 x).sum from
    (not_lt_of_ge hm) (this _ _ (pow_dvd_pow 2 h.le)
      fun d => (by decide : ¬ 5 ∣ 2) (prime_five.dvd_of_dvd_pow d))
  intro r
  induction r with
  | zero => exact fun _ _ _ => zero_le _
  | succ r ih =>
    intro x hx h5
    let k := 4 ^ r
    have H : 1 < 10 := by decide
    have hp : 0 < 10 ^ k := by positivity
    -- The high block contributes at least one, since 2^(4*k) ≥ 10^k.
    have hq : 0 < x / 10 ^ k := by
      apply Nat.div_pos _ hp
      refine le_trans ?_ (Nat.le_of_dvd (by grind) hx)
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by decide) k
    -- The low block inherits the required power of two and remains nonzero modulo five.
    have lo := ih (x % 10 ^ k)
      ((dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) k)).2
        ((pow_dvd_pow 2 (Nat.pow_le_pow_right (by decide) (Nat.le_succ r))).trans hx))
      (mt (dvd_mod_iff (dvd_trans (by decide : 5 ∣ 10) (dvd_pow_self 10 (by unfold k; positivity)))).1 h5)
    have hi := lt_of_lt_of_le (pos_of_ne_zero (getLast_digit_ne_zero 10 hq.ne'))
      (List.le_sum_of_mem (List.getLast_mem _))
    have L := (digits_length_le_iff H _).2 (Nat.mod_lt x hp)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le L
    have E := digits_append_zeroes_append_digits (k := t) (n := x % 10 ^ k) H hq
    rw [← ht, Nat.mod_add_div] at E
    rw [← E, List.sum_append, List.sum_append]
    omega
