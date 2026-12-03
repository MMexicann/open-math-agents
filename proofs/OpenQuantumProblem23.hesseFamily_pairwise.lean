import FormalConjectures.OpenQuantumProblems.«23»

/-! Direct pairwise overlap calculation for the nine Hesse qutrit states.
The original proof is due to @HudZah (PR #407), with the coordinate
certificate by @joshuadc11 (PR #13355). -/

open OpenQuantumProblem23 Real Fin Complex

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hesseFamily_pairwise := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [overlapSq, hesseFamily, vec3, sum_univ_three] <;>
    simp [normSq_apply, ω, sicOverlapSq, pow_two] <;>
    ring_nf <;> norm_num [hesseS, sqrt_eq_rpow, ← rpow_mul_natCast]
