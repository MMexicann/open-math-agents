import OMAStatements.S_oeis_a158509

-- A158509. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/proofs/oeis-a158509.lean#L5-L19 (via LTS Wiki)
-- Combine the order and allowed residues of each prime before testing the square.
open Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a158509.main := by
  rintro (_|_|j) _ ⟨m, hs⟩ he <;> simp [OMA.S_oeis_a158509.prime] at *
  have L (i : ℕ) :=
    let p := prime_nth_prime i
    And.intro (nth_strictMono (p := Nat.Prime) infinite_setOfPred_prime i.lt_add_one)
      (And.intro p.eq_two_or_odd (p.eq_one_or_self_of_dvd 5))
  have := L j
  have := L (j+1)
  have := L (j+1+1)
  have := mul_mod m m 20
  have : m % 20 < 20 := by omega
  have : nth Nat.Prime j % 20 = 11 := by interval_cases m % 20 <;> omega
  have : nth Nat.Prime (j+1) = nth Nat.Prime j + 2 := by omega
  omega
