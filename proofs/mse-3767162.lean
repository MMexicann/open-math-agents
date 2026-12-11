import OMAStatements.S_mse_3767162

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-3767162.lean#L3-L18 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mse_3767162.main := by
  rintro n ⟨a,b,h⟩
  obtain ⟨x,y,e⟩ := (@Nat.eq_sq_add_sq_iff n).2 fun q m r => by
    obtain ⟨p,d,u⟩ := Nat.mem_primeFactors.mp m
    have := Fact.mk p
    have := (@Nat.eq_sq_add_sq_iff (n * (a.den * b.den)^2)).1
      ⟨(a.num*b.den).natAbs, (b.num*a.den).natAbs, by
        zify [sq_abs]
        qify
        rw [h, ← a.mul_den_eq_num, ← b.mul_den_eq_num]
        ring⟩ q (Nat.primeFactors_mono (dvd_mul_right ..) (by positivity) m) r
    simpa [Nat.padicValNat_def, Nat.multiplicity_mul, u, parity_simps] using this
  exact ⟨x,y,by exact_mod_cast e⟩
