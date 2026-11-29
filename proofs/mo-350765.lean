import OMAStatements.S_mo_350765
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Earlier Lean proofs by @ivillar and @etaubman.

open Matrix
open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350765.main) := by
  rintro ⟨C, hC, h⟩
  let t := C + 1
  let u := t ^ 2 + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![1, -t; 0, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -t; -t, u]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![u⁻¹, 1]
  let e : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)
  have hA : A.PosDef := by
    have hgram : A = Uᴴ * U := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [A, U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          of_apply, cons_val_zero, cons_val_one, star_trivial] <;> simp [u] <;> ring
    rw [hgram]
    apply PosDef.conjTranspose_mul_self
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det]
    norm_num [U, det_fin_two_of]
  have hB : B.PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i <;> simp [hu]
  have ha : A⁻¹ = !![u, t; t, 1] := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one] <;>
        simp [u] <;> ring
  have hb : B⁻¹ = diagonal ![u, 1] := by
    apply inv_eq_right_inv
    change diagonal (![u⁻¹, 1] : Fin 2 → ℝ) * diagonal ![u, 1] = 1
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hu.ne']
  have hentry := (norm_apply_le_norm ((A.submatrix e e)⁻¹ - (B.submatrix e e)⁻¹)
      (i := 0) (j := 0)).trans (h 2 1 e A B hA hB)
  have hu1 : 1 - u = -(t ^ 2) := by dsimp [u]; ring
  have hlow : t ^ 2 ≤ C * ‖A⁻¹ - B⁻¹‖ := by
    simpa [A, B, e, submatrix_apply, Ring.inverse_eq_inv, hu1, abs_of_nonneg (sq_nonneg t)]
      using hentry
  have hup : ‖A⁻¹ - B⁻¹‖ ≤ t := by
    rw [ha, hb]
    apply (Matrix.norm_le_iff ht.le).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [abs_of_nonneg ht.le, ht.le]
  have := hlow.trans (mul_le_mul_of_nonneg_left hup hC.le)
  dsimp [t] at this
  nlinarith
