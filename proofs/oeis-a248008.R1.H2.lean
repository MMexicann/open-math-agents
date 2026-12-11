import OMAReductions.R_oeis_a248008_R1

-- Original proof by @lennyRug.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a248008.R1.H2.lean#L8-L23 (via LTS Wiki)
open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a248008_R1.H2 := by
  intro n p hn hp hpn hdvd
  refine ⟨p, hp.pos, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpn),
    sigma_one_apply p, hp.sum_divisors]
  apply (Nat.dvd_add_iff_left hdvd).mpr
  rw [← add_mul, show p + 1 + (n - 1) = p + n by omega]
  exact dvd_mul_right _ _
