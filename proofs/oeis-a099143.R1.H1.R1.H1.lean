import OMAReductions.R_oeis_a099143_R1_H1_R1

/- A common prime jump divides 6, so the larger input would divide 3!. -/
theorem OMA.solution : OMA.R_oeis_a099143_R1_H1_R1.H1 := by
  intro k m hk _ hm h₁ h₂ n₁ n₂
  have key (j : ℕ) (hj : j ∣ m.factorial) (hn : ¬ j ∣ (m - 1).factorial) : m ∣ j := by
    by_contra h
    apply hn
    apply (hm.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left
    rwa [Nat.mul_factorial_pred hm.ne_zero]
  have d : m ∣ 2 * 3 := by simpa using Nat.dvd_sub (key _ h₂ n₂) (key _ h₁ n₁)
  have b : m ≤ 3 := by
    rcases hm.dvd_mul.mp d with t | t <;> have := Nat.le_of_dvd (by decide) t <;> omega
  have := Nat.le_of_dvd (by decide : 0 < (3 : ℕ).factorial) (h₂.trans (Nat.factorial_dvd_factorial b))
  change k + 6 ≤ 6 at this
  omega
