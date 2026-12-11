import OMAStatements.S_oeis_a016789

-- Original proof by @JamesSlash. Previous shortening by @andres-aguilar-dev.
-- Fermat approach previously used by @kyka776.
-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a016789.lean#L7-L15 (via LTS Wiki)
-- Use Fermat directly over the integers and choose both witnesses by division.
theorem OMA.solution : type_of% @OMA.S_oeis_a016789.main := by
  intro y
  have := Int.prime_dvd_pow_self_sub Nat.prime_three y
  unfold OMA.S_oeis_a016789.a
  constructor <;> intro <;> [use (y : ℤ)^3/3; use y/3] <;> omega
