import OMAStatements.S_mo_111814

open OMA.S_mo_111814 Filter

-- Original disproof by @dogaozden, previously shortened by @dreadloop.
-- All four blocks are identities. Only the first two entries of the first column are needed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-111814.lean#L47-L55 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_111814.main) := by
  intro h
  have d : IsDiagonalizable (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨1, isUnit_one, fun _ => 1, by simp⟩
  obtain ⟨L, hL⟩ := h 1 1 1 1 1
    ⟨1, isUnit_one, fun _ => 1, by simp, ⟨0, rfl⟩, fun _ => Or.inl rfl⟩ d d d
  let M := blockM (n := 1) 1 1 1 1
  have entries (k : ℕ) : (M ^ k) (0, 0) (0, 0) = 1 ∧ (M ^ k) (1, 0) (0, 0) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      generalize M ^ k = X at ih ⊢
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one]
      simp [M, blockM, ih.1, ih.2, add_comm]
  have t := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL (1, 0)) (0, 0)
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _
    (t.congr fun k => (entries k).2)
