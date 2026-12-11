import OMAStatements.S_oeis_a068129

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a068129.lean#L7-L50 (via LTS Wiki)
open Nat in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068129.main) := by
  intro h
  obtain ⟨_, ⟨⟨m, rfl⟩, hm⟩, z⟩ := (h 1 le_rfl ⟨1, rfl⟩).exists_gt 10
  change (digits 10 (m * (m + 1) / 2)).sum = 1 at hm
  have H (l : List ℕ) (u : l.sum ≤ 1) : ∃ k : ℕ, ofDigits 10 l = l.sum * 10 ^ k := by
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons a t ih =>
      rw [List.sum_cons] at u ⊢
      obtain ⟨k, e⟩ := ih (by omega)
      rw [ofDigits_cons, e]
      by_cases ha : a = 0
      · exact ⟨k + 1, by rw [ha, pow_succ]; ring⟩
      · exact ⟨0, by simp [show t.sum = 0 by omega]⟩
  obtain ⟨k, e⟩ := H _ hm.le
  rw [ofDigits_digits, hm, one_mul] at e
  have E := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one m)
  have hm : 1 < m := by nlinarith only [z, E]
  rw [e] at E z
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> nlinarith
  have P := prime_five.isPrimePow.pow (show k ≠ 0 by omega)
  have d : 5 ^ k ∣ m * (m + 1) := by
    rw [← E]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) k) _
  have B : 5 ^ k ≤ m + 1 := by
    rcases (Coprime.isPrimePow_dvd_mul (by simp) P).mp d with q | q <;>
      have := Nat.le_of_dvd (by omega) q <;> omega
  -- For k ≥ 2 the square of this prime power already exceeds twice the product.
  have A := Nat.pow_le_pow_left (by decide : 2 * 10 ≤ 5 ^ 2) k
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_mul] at A
  have C := Nat.mul_le_mul_right (10 ^ k) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  nlinarith [Nat.pow_le_pow_left B 2]
