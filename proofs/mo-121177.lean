import OMAStatements.S_mo_121177

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-121177.lean#L3-L22 (via LTS Wiki)
open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_121177.main := by
  intro k _ n I A
  constructor
  · rintro ⟨m, ⟨e⟩⟩
    refine ⟨(Ideal.Quotient.isDomain_iff_prime I).mp e.symm.toMulEquiv.isDomain,
      m, e.toAlgHom ∘ X, ?_, by simpa using e.trdeg_eq.symm⟩
    rw [Algebra.adjoin_range_eq_range_aeval, ← aeval_unique e.toAlgHom, AlgHom.range_eq_top]
    exact e.surjective
  · rintro ⟨hp, m, a, ha, ht⟩
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range a)) A :=
      Algebra.isIntegral_of_surjective fun z => ⟨⟨z, by simp [ha]⟩, rfl⟩
    have hi := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k a
      (by simp [ht])).1
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at ha
    exact ⟨m, ⟨AlgEquiv.ofBijective (aeval a) ⟨hi, ha⟩⟩⟩
