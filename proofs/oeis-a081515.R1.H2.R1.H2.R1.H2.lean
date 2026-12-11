import OMAReductions.R_oeis_a081515_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @MMexicann
-- The kernel only searches the first fifty offsets from each triangular
-- number. A composite below 1001² has a factor dividing 1000 factorial.
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a081515_R1_H2_R1_H2_R1.H2 := by
  intro n hn hb
  have check : ∀ n ≤ 1000, 600 < n → ∃ d < 50,
      let q := n*(n+1)/2+d
      1 < q ∧ q < 1001^2 ∧ q.Coprime (Nat.factorial 1000) := by
    decide +kernel
  obtain ⟨d,hd,hl,hu,hc⟩ := check n hb hn
  refine ⟨n*(n+1)/2+d,?_,by omega,by omega⟩
  have t := (Nat.coprime_factorial_iff hl.ne').mp hc
  by_contra x
  exact hu.not_ge ((Nat.pow_le_pow_left t 2).trans (Nat.minFac_sq_le_self hl.le x))
