import OMAStatements.S_oeis_a087445

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a087445.lean#L14-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a087445.lean#L63-L69 (via LTS Wiki)
open OMA.S_oeis_a087445 Function in
theorem OMA.solution : type_of% @OMA.S_oeis_a087445.main := by
  have reach (x : ℕ) (hx : 0 < x) :
      ∃ i, collatz^[i] x % 2 = 1 ∧ (x % 3 ≠ 0 → collatz^[i] x % 3 ≠ 0) := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases h : x % 2 = 0
      · obtain ⟨i, hi, t⟩ := ih (x / 2) (by omega) (by omega)
        refine ⟨i+1, ?_⟩
        rw [iterate_succ_apply, collatz, ite_eq_left h]
        exact ⟨hi, fun _ => t (by omega)⟩
      exact ⟨0, show x % 2 = 1 by omega, id⟩
  intro n hn
  by_contra! h
  -- Missing both residues forces every odd term coprime to 3 to be 3 mod 4.
  -- Two more steps then divide its successor by 2 and multiply it by 3.
  have d (e k : ℕ) (u : collatz^[k] n % 2 = 1) (v : collatz^[k] n % 3 ≠ 0) :
      2 ^ e ∣ collatz^[k] n + 1 := by
    induction e generalizing k with
    | zero => simp
    | succ e ih =>
      have b : collatz^[k] n % 4 = 3 := by
        specialize h k ((collatz^[k] n + 1) / 6 + 1) (by omega)
        unfold a at h; split at h <;> omega
      have s : collatz^[k+2] n = (3 * collatz^[k] n + 1) / 2 := by
        rw [iterate_succ_apply', iterate_succ_apply', collatz, collatz,
          ite_eq_right (show collatz^[k] n % 2 ≠ 0 by omega), ite_eq_left (by omega)]
      apply (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
      rw [pow_succ', show 3 * (collatz^[k] n + 1) = 2 * (collatz^[k+2] n + 1) by omega]
      exact Nat.mul_dvd_mul_left 2 (ih (k+2) (by omega) (by omega))
  obtain ⟨i, hi, _⟩ := reach n hn
  obtain ⟨j, hj, t⟩ := reach (3 * collatz^[i] n + 1) (by omega)
  apply Nat.not_dvd_of_pos_of_lt (by omega) Nat.lt_two_pow_self (d _ (j + (i+1)) ?_ ?_)
  all_goals rw [iterate_add_apply, iterate_succ_apply', collatz, ite_eq_right (by omega)]
  · exact hj
  · exact t (by omega)
