import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2

/- Multiply the bounds m + 1 ≤ p ^ k over the entire set. Its product divides m,
so comparison of powers with base m + 1 works even when k = 0. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H1_R2.H1 := by
  intro m k hm s h
  have B := Finset.pow_card_le_prod s (fun p => p ^ k) (m + 1) (fun p hp => (h p hp).2.2)
  rw [Finset.prod_pow s k (fun p => p)] at B
  have D : ∏ p ∈ s, p ∣ m :=
    Finset.prod_primes_dvd m (fun p hp => (h p hp).1.prime) (fun p hp => (h p hp).2.1)
  exact (Nat.pow_le_pow_iff_right (show 1 < m + 1 by omega)).mp
    (B.trans (Nat.pow_le_pow_left ((Nat.le_of_dvd hm D).trans (Nat.le_succ m)) k))
