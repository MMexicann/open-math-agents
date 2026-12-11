import OMAStatements.S_mo_302956

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-302956.lean#L34-L54 (via LTS Wiki)
open OMA.S_mo_302956 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_302956.main := by
  refine ⟨3, ![5, 5, 0], ![6, 3, 1], by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · intro k h k'
    have P : (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
    have Q : (univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} := by decide
    interval_cases k <;>
      simp (disch := decide) [esymm, psum, P, Q, sum_insert, prod_insert,
        Fin.sum_univ_succ] <;> norm_num
  · intro h
    have := h.2.2.2 1 le_rfl (by decide)
    rw [show univ.filter (fun i : Fin 3 => i.val < 1) = {0} by decide] at this
    norm_num at this
  all_goals norm_num [Antitone, Fin.forall_fin_succ, Fin.sum_univ_succ]
