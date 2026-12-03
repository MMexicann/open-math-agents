import OMAStatements.S_oeis_a257905

-- In @Genbox's counterexample, the orbit from (3, 0) repeats its initial position after two steps.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a257905.main) :=
  fun h => nomatch @(h 3 0).1.1 0 2 rfl
