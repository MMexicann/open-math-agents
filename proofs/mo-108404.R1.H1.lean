import OMAReductions.R_mo_108404_R1

-- Step mo-108404.R1.H1: hypothesis H1 of reduction mo-108404.R1
-- Credit: @MMexicann

-- Shortened from @LordMike's proof. Every nonzero eigenvector generates V
-- over H, so commuting with H transports its eigenvalue to every vector.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-108404.R1.H1.lean#L8-L62 (via LTS Wiki)
theorem OMA.solution : OMA.R_mo_108404_R1.H1 := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ hc hV
  have := IsSimpleModule.nontrivial H V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have gen := IsSimpleModule.toSpanSingleton_surjective H hv
  have : FiniteDimensional k V := Module.Finite.of_surjective
    ((LinearMap.toSpanSingleton H V v).restrictScalars k) gen
  suffices Module.finrank k V = 1 by rw [this]; exact one_dvd _
  apply (finrank_eq_one_iff_of_ne_zero' v hv).2
  intro x
  obtain ⟨a, rfl⟩ := gen x
  obtain ⟨c, h⟩ := Module.End.exists_eigenvalue (Algebra.lsmul k k V a)
  obtain ⟨w, hw⟩ := h.exists_hasEigenvector
  have he : a • w = c • w := Module.End.mem_eigenspace_iff.mp hw.1
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective H hw.2 v
  change b • w = v at hb
  refine ⟨c, ?_⟩
  change c • v = a • v
  rw [← hb, smul_smul a, hc a b, ← smul_smul, he, smul_comm b c]
