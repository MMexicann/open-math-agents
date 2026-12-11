import OMAStatements.S_oeis_a307616

-- Shorter proof by @MMexicann using @xor2k's counterexample, also shortened by @algiadev8.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/51880
open OMA.S_oeis_a307616

-- Replace the unbounded prime-power witness by counting distinct prime divisors.
private abbrev good (n k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ i ∈ Finset.Icc 1 n,
    i / i.gcd k = 1 ∨ (i / i.gcd k).primeFactors.card = 1

private lemma value (n k : ℕ) (h : good n k ∧ ∀ m < k, ¬ good n m) : a307616 n = k := by
  classical
  rw [a307616, Nat.find_eq_iff]
  simpa only [good, Finset.mem_Icc, and_imp, validA307616, isPrimePowerOrOne,
    isPrimePow_iff_card_primeFactors_eq_one] using h

set_option maxHeartbeats 2400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a307616.main) := by
  intro h
  have d : a307616 76 ∣ a307616 77 := ⟨_, h 77 (by decide)⟩
  rw [value 76 360 (by decide +kernel), value 77 840 (by decide +kernel)] at d
  exact (by decide : ¬ 360 ∣ 840) d
