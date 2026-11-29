import OMAStatements.S_oeis_a203530

open OMA.S_oeis_a203530

-- Original disproof by @agchua. Previous shortening by @nikkkitp.
theorem OMA.disproof : ¬ (type_of% @main) := by
  intro h
  have composite (n k : ℕ)
      (certificate : Nat.count (fun j => 1 < j ∧ ¬j.Prime) n = k ∧ 1 < n ∧ ¬n.Prime := by decide) :
      c k = n := certificate.1 ▸ Nat.nth_count certificate.2
  specialize h 4 (by decide)
  norm_num [a, sf, Finset.prod_range_succ, Nat.factorial,
    composite 4 0, composite 6 1, composite 8 2, composite 9 3] at h
