import OMAReductions.R_LehmerTotient_lehmer_totient_R1

/- Recover S as the prime factors of its product, then cancel in Euler’s formula. -/
theorem OMA.solution : OMA.R_LehmerTotient_lehmer_totient_R1.H1 := by
  intro S h hp
  have hf := Nat.primeFactors_prod hp
  have hb : 1 < ∏ p ∈ S, p := Nat.nonempty_primeFactors.mp (by
    rw [hf]
    exact Finset.card_pos.mp (by omega))
  refine ⟨hb, fun hh => ?_, ?_⟩
  · rw [(Nat.prime_iff.mpr hh).primeFactors] at hf
    rw [← hf, Finset.card_singleton] at h
    omega
  · have ht := Nat.totient_mul_prod_primeFactors (∏ p ∈ S, p)
    rw [hf, mul_comm] at ht
    exact Nat.eq_of_mul_eq_mul_left (by omega) ht
