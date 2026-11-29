import OMAStatements.S_mo_179651

open Matrix OMA.S_mo_179651
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

private def twoPoint (t : ℝ) : Fin 2 → ℝ := ![t, 1 - t]
private def direction : Fin 2 → ℝ := ![1, -1]

private theorem sqrt_trace_two (t a : ℝ) (ha : 0 ≤ a) (he : 2 * a * a = t * (1 - t)) :
    sqrtTrace (twoPoint t) = 2 * a := by
  let S := a • vecMulVec direction (star direction)
  have hs : S * S = OMA.S_mo_179651.covariance (twoPoint t) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S, direction, twoPoint, OMA.S_mo_179651.covariance, Matrix.mul_apply,
        Fin.sum_univ_two, vecMulVec, diagonal_apply, Fin.ext_iff, Matrix.smul_apply,
        smul_eq_mul] <;> nlinarith
  have hp : S.PosSemidef := (Matrix.posSemidef_vecMulVec_self_star direction).smul ha
  rw [sqrtTrace, CFC.sqrt_unique hs hp.nonneg]
  change (a • vecMulVec direction (star direction)).trace = _
  rw [trace_smul, trace_vecMulVec]
  norm_num [direction, dotProduct, Fin.sum_univ_two, smul_eq_mul, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179651.main) := by
  intro H
  have h := H 2 (twoPoint (1 / 9)) (twoPoint (8 / 9)) (5 / 7)
    (by norm_num [InSimplex, twoPoint, Fin.forall_fin_two, Fin.sum_univ_two])
    (by norm_num [InSimplex, twoPoint, Fin.forall_fin_two, Fin.sum_univ_two])
    (by norm_num) (by norm_num)
  have hmix : (5 / 7 : ℝ) • twoPoint (1 / 9) + (1 - 5 / 7 : ℝ) • twoPoint (8 / 9) =
      twoPoint (1 / 3) := by
    funext i
    fin_cases i <;> norm_num [twoPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hmix, sqrt_trace_two (1 / 9) (2 / 9) (by norm_num) (by norm_num),
    sqrt_trace_two (8 / 9) (2 / 9) (by norm_num) (by norm_num),
    sqrt_trace_two (1 / 3) (1 / 3) (by norm_num) (by norm_num)] at h
  norm_num [twoPoint, Fin.sum_univ_two] at h
