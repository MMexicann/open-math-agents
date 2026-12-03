import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2
import Mathlib.Tactic.Linarith

-- Uses the same consecutive squares as the first proof in PR #172470.
theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro t _ ht s hs
  by_cases h : s ≤ 4 * t
  · have hb := Nat.pow_le_pow_left h 2
    nlinarith
  · have hb := Nat.pow_le_pow_left (show 4 * t + 1 ≤ s by omega) 2
    nlinarith
