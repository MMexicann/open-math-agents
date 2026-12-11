import OMAStatements.S_mo_428658

open OMA.S_mo_428658 MeasureTheory

-- Original proof and trace estimate by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-428658.lean#L9-L23 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-428658.lean#L27-L49 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  have bound (R : Matrix.orthogonalGroup (Fin n) ℝ) :
      |Matrix.trace (R.val * M)| ≤ entrySum M := by
    unfold Matrix.trace entrySum
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using entry_norm_bound_of_unitary R.2 j i)
  let f := fun R : Matrix.orthogonalGroup (Fin n) ℝ => Real.exp (Matrix.trace (R.val * M))
  have hv : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.val) :=
    continuous_induced_dom
  have hc : Continuous f := Real.continuous_exp.comp ((hv.matrix_mul continuous_const).matrix_trace)
  have hi : Integrable f μ := by
    refine (integrable_const (Real.exp (entrySum M))).mono' hc.aestronglyMeasurable ?_
    refine ae_of_all _ fun R => ?_
    unfold f
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_of_abs_le (bound R))
  constructor
  · simpa [f] using integral_mono (integrable_const (Real.exp (-entrySum M))) hi
      (fun R => Real.exp_le_exp.mpr (neg_le_of_abs_le (bound R)))
  · simpa [f] using integral_mono hi (integrable_const (Real.exp (entrySum M)))
      (fun R => Real.exp_le_exp.mpr (le_of_abs_le (bound R)))
