import OMAReductions.R_oeis_a014085_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @MMexicann
-- Search short offsets by a single gcd per candidate. Below the next square,
-- any proper least prime factor divides the factorial of the band endpoint.
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a014085_R1_H2_R1_H2_R1.H2 := by
  intro n hn hb
  have check : ∀ n ≤ 1750, 1450 < n → ∃ d < 110, Nat.Coprime (n^2+d+1) (Nat.factorial 1750) := by
    decide +kernel
  obtain ⟨d,hd,h⟩ := check n hb hn
  have hp : 1 < n^2+d+1 := by
    have : 0 < n^2 := Nat.pow_pos (by omega)
    omega
  have hu : n^2+d+1 < (n+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  refine ⟨_,?_,by omega,hu⟩
  have hfac := (Nat.coprime_factorial_iff hp.ne').mp h
  by_contra x
  exact hu.not_ge ((Nat.pow_le_pow_left (hb.trans_lt hfac) 2).trans (Nat.minFac_sq_le_self hp.le x))
