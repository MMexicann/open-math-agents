import OMAStatements.S_mo_273037

-- For two points the complete relation has rank at most one. Every proper
-- reflexive subrelation has rank two, including both the order and equality.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-273037.lean#L6-L15 (via LTS Wiki)
open OMA.S_mo_273037 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273037.main) := by
  intro h
  have L S (hr : ∀ i : Fin 2, S i i) i j (g : ¬ S i j) : rk S = 2 :=
    IsLeast.csInf_eq ⟨⟨1, by simp, fun a b f => one_apply_ne fun e => f (e ▸ hr a), by simp⟩,
      fun r ⟨M, hd, hz, e⟩ => by
        rw [← e, rank_of_det_ne_zero] <;>
          fin_cases i <;> fin_cases j <;> simp_all [det_fin_two]⟩
  have := (h 2 ⊤ (· ≤ ·) ⟨fun _ => trivial, fun S ⟨hr, _, i, j, _, g⟩ => by
    rw [L S hr i j g]
    exact Nat.lt_succ_of_le (le_trans (Nat.sInf_le ⟨vecMulVec 1 1, by simp, by simp, rfl⟩)
      (rank_vecMulVec_le _ _))⟩ (by unfold ProperSub; decide)).2 Eq (by unfold ProperSub; decide)
  rw [L _ le_refl 1 0 (by decide), L _ Eq.refl 0 1 (by decide)] at this
  omega
