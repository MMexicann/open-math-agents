import OMAStatements.S_oeis_a182208

-- A182208. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a182206.lean#L6-L12 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a182208.lean#L4-L16 (via LTS Wiki)
open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a182208.main := by
  rintro C ⟨hc, -, h⟩ a
  have : NeZero C := ⟨by omega⟩
  have d : carmichael 7 ∣ C - 1 := by
    refine (carmichael_dvd a).trans ?_
    rw [carmichael_eq_exponent', Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    apply Units.ext
    simpa using (ZMod.natCast_eq_natCast_iff ..).2 (h _ (ZMod.val_coe_unit_coprime u))
  rw [carmichael_of_prime (by decide : Nat.Prime 7)] at d
  -- The cofactor of 7 is 1 modulo 6, so we may take the other factor to be 1.
  exact ⟨0, C / 42, .inl (by omega)⟩
