import OMAStatements.S_mo_423295
import Mathlib.Tactic.LinearCombination

open Matrix Complex

-- The diagonal version of the question is refuted by Ilya Bogdanov's rank-one example,
-- up to conjugation. Original Lean disproof by @yhay81. Here the off-diagonal
-- entry is a product of two nonzero factors, so no determinant is needed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-423295.lean#L37-L44 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423295.main) := by
  intro h
  let v : Fin 2 → ℂ := ![1, I]
  obtain ⟨P, hp, hd⟩ := h 2 (vecMulVec v (star v))
    (by rw [IsHermitian, conjTranspose_vecMulVec, star_star])
  have nz (i : Fin 2) : (P *ᵥ v) i ≠ 0 := by
    intro hz
    change (∑ j, P i j * v j) = 0 at hz
    simp [Fin.sum_univ_two, v] at hz
    have e := congrFun (congrFun hp i) i
    simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq,
      eq_neg_of_add_eq_zero_left hz] at e
    exact (zero_ne_one : (0 : ℂ) ≠ 1) (by linear_combination e - (P i 1)^2 * I_sq)
  rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec] at hd
  exact mul_ne_zero (nz 0) (star_ne_zero.2 (nz 1)) (hd (show (0 : Fin 2) ≠ 1 by decide))
