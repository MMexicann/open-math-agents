import OMAReductions.R_mse_4887134_R1

/- The prime is 1 modulo 3, hence distinct from 2. -/
theorem OMA.solution : OMA.R_mse_4887134_R1.H1 := by
  intro k _ hp
  exact Nat.ModEq.pow_card_sub_one_eq_one hp ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
