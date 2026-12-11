import OMAStatements.S_mo_405725

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-405725.lean#L5-L37 (via LTS Wiki)
open PadicInt in
theorem OMA.solution : type_of% @OMA.S_mo_405725.main := by
  intro p q hp hq hne K _ _ _ _ _ _ _ _ ζ hζ
  have hx : ‖(p : ℚ_[p]) / q‖ < 1 := by
    rw [norm_div, Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hq).mpr hne),
      div_one]
    exact Padic.norm_natCast_lt_one_iff.mpr (dvd_refl _)
  let x : ℤ_[p] := ⟨_, hx.le⟩
  refine ⟨x, rfl, ?_⟩
  -- Reduction modulo p is constant on each open ball of radius 1 and sends x to zero.
  have red (z : ℤ_[p]) (hz : ‖z‖ < 1) : toZMod z = 0 := by
    rw [← RingHom.mem_ker, ker_toZMod]
    exact PadicInt.not_isUnit_iff.mpr hz
  let χ : AddChar ℤ_[p] K := (AddChar.zmodChar p hζ).compAddMonoidHom toZMod.toAddMonoidHom
  have hc : Continuous χ := by
    apply Metric.continuous_iff.mpr
    intro a ε hε
    refine ⟨1, zero_lt_one, fun b hab => ?_⟩
    have hm := red (b - a) (by simpa [dist_eq_norm] using hab)
    rw [map_sub, sub_eq_zero] at hm
    simpa [χ, hm] using hε
  have h1 : χ 1 = ζ := by simpa [χ] using AddChar.zmodChar_apply' hζ 1
  have h0 : χ x = 1 := by simp [χ, red x hx]
  let f : C(ℤ_[p], K) := ⟨χ, hc⟩
  simpa only [mahlerTerm_apply, mahler_apply, f, ContinuousMap.coe_mk,
    fwdDiff_addChar_eq, AddChar.map_zero_eq_one, mul_one, h1, h0] using
    ContinuousMap.hasSum_apply (hasSum_mahler f) x
