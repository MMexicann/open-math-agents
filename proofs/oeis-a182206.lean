import OMAStatements.S_oeis_a182206

-- A182206. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a182206.lean#L6-L12 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a182206.lean#L14-L29 (via LTS Wiki)
open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a182206.main := by
  intro C h a b
  have hc := h.1
  have : NeZero C := ⟨by omega⟩
  have d : carmichael 73 ∣ C - 1 := by
    refine (carmichael_dvd b).trans ?_
    rw [carmichael_eq_exponent', Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    apply Units.ext
    simpa using (ZMod.natCast_eq_natCast_iff ..).2 (h.2.2 _ (ZMod.val_coe_unit_coprime u))
  rw [carmichael_of_prime (by decide : Nat.Prime 73)] at d
  -- The only smaller cofactor allowed modulo 72 is 37.
  have e : C ≠ 37 * 73 * 37 := by
    rintro rfl
    exact (by decide +kernel : ¬ (2 ^ (37 * 73 * 37 - 1) ≡ 1 [MOD 37 * 73 * 37]))
      (h.2.2 2 (by decide))
  exact ⟨(C / (37 * 73) - 91) / 18, by omega⟩
