import OMAStatements.S_oeis_a182381

-- A182381. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a182381.lean#L7-L21 (via LTS Wiki)
open ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a182381.main := by
  rintro C ⟨hc, -, h⟩ a b
  have : NeZero C := ⟨by omega⟩
  have f {p : ℕ} (d : p ∣ C) (q : p.Prime) : p - 1 ∣ C - 1 := by
    rw [← carmichael_of_prime q]
    refine (carmichael_dvd d).trans ?_
    rw [carmichael_eq_exponent']
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => Units.ext ?_
    simpa using (ZMod.natCast_eq_natCast_iff ..).2 (h _ (ZMod.val_coe_unit_coprime u))
  have := f a (by decide)
  have := f b (by decide)
  exact ⟨C / 952, by omega⟩
