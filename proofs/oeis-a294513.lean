import OMAStatements.S_oeis_a294513

-- Shorter proof by @MMexicann using @jleguina's counterexample.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/13219
-- The single instance suffices, independently of its minimality.
open OMA.S_oeis_a294513

set_option maxHeartbeats 2400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a294513.main) := by
  intro h
  specialize h 1891
  revert h
  decide +kernel
