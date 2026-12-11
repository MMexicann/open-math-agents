import OMAStatements.S_oeis_a061101

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a061101.lean#L19-L44 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a061101.lean#L7-L7 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a061101.lean#L9-L17 (via LTS Wiki)
-- Enumerate the two possible square roots in each block of nine.
open OMA.S_oeis_a061101 in
theorem OMA.solution : type_of% @OMA.S_oeis_a061101.main := by
  have q (x : ℕ) : digitalRoot (x ^ 2) = 7 ↔ x % 9 = 4 ∨ x % 9 = 5 := by
    have h (m) : digitalRoot m = 7 ↔ m % 9 = 7 := by unfold digitalRoot; split <;> omega
    rw [h, Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 9)
    interval_cases x % 9 <;> decide
  let r (i : ℕ) := 9 * (i / 2) + 4 + i % 2
  let P (m : ℕ) := IsSquare m ∧ digitalRoot m = 7
  have t : StrictMono r := by intro i j h; dsimp [r]; omega
  have u := t.nat_pow (by decide : 2 ≠ 0)
  have e : Set.ofPred P = Set.range (fun i => r i ^ 2) := by
    ext m
    constructor
    · rintro ⟨⟨x, rfl⟩, h⟩
      rw [← sq, q] at h
      refine ⟨2 * (x / 9) + x % 9 - 4, ?_⟩
      rw [← sq]
      apply congrArg (fun y : ℕ => y ^ 2)
      dsimp [r]; omega
    · rintro ⟨i, rfl⟩
      exact ⟨⟨_, sq _⟩, (q _).2 (by dsimp [r]; omega)⟩
  have I : (Set.ofPred P).Infinite := e ▸ Set.infinite_range_of_injective u.injective
  have E := ((Nat.nth_strictMono I).range_inj_of_wellFoundedLT u).mp
    ((Nat.range_nth_of_infinite I).trans e)
  intro n hn
  rw [show a n = r (n - 1) ^ 2 from congrFun E _, Nat.cast_pow, show (4 : ℤ) = 2 ^ 2 by rfl, ← mul_pow]
  constructor <;> rintro ⟨i,h⟩ <;> congr 1 <;> dsimp [r] <;> omega
