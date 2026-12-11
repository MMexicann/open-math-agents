import OMAStatements.S_mo_426031

open OMA.S_mo_426031 Matrix

-- Original disproof by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-426031.lean#L8-L66 (via LTS Wiki)
-- Here J is not orthogonal. The kernel is trivial even though A reverses orientation.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426031.main) := by
  intro h
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -2, -1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have hj : J * J = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, mul_apply, Fin.sum_univ_two, one_apply]
  have ha : A.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [A, one_apply]
  have hl : linearPart J A = -J := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [linearPart, J, A, mul_apply, Fin.sum_univ_two]
  have hk : ∀ v, (linearPart J A).transpose *ᵥ v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range (0 : Fin 0 → Fin 2 → ℝ)) := by
    intro v
    rw [hl, transpose_neg, neg_mulVec, neg_eq_zero]
    simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot]
    constructor
    · intro hv
      have hh := congrArg (fun w => J.transpose *ᵥ w) hv
      simpa only [mulVec_mulVec, ← transpose_mul, hj, transpose_neg,
        transpose_one, neg_mulVec, one_mulVec, mulVec_zero, neg_eq_zero] using hh
    · rintro rfl
      exact mulVec_zero _
  have hx := (h 2 0 J A 0 0 hj ha linearIndependent_empty_type
    (fun i => Fin.elim0 i) hk (fun i => Fin.elim0 i)).2.1
  norm_num [A, det_fin_two] at hx
