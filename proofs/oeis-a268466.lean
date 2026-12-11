import OMAStatements.S_oeis_a268466

-- A268466. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/oeis-a268466.lean#L16-L51 (via LTS Wiki)
open Finset OMA.S_oeis_a268466

theorem OMA.solution : type_of% @OMA.S_oeis_a268466.main := by
  refine Set.infinite_of_forall_exists_gt fun k => ?_
  have := (k+1).lt_two_pow_self
  refine ⟨2 ^ (k+1), ⟨by omega, ?_⟩, by omega⟩
  have d : 2 ∣ 2 ^ (k+1) := dvd_pow_self 2 (by omega)
  rw [(even_iff_two_dvd.mpr d).neg_one_pow]
  norm_cast
  unfold a
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have e : 2 ^ (k+1) + 1 ≡ 1 [MOD 2 ^ (k+1)] := by simp [Nat.ModEq]
    simpa using e.pow _
  · rintro m ⟨hm, hc⟩
    have ho := (Nat.odd_iff.mpr (hc.of_dvd d)).of_dvd_nat (dvd_pow_self m (by omega))
    -- An odd number of odd summands makes the geometric factor cancellable.
    have hs : Odd (∑ i ∈ range m, m ^ i) := by
      simp [odd_sum_iff_odd_card_odd, ho.pow, ho]
    have hd : 2 ^ (k+1) ∣ (m - 1) * ∑ i ∈ range m, m ^ i := by
      rw [mul_comm, geom_sum_mul_of_one_le hm.le]
      exact hc.symm.dvd'
    have := Nat.le_of_dvd (by omega)
      (((Nat.coprime_two_left.2 hs).pow_left _).dvd_of_dvd_mul_right hd)
    omega
