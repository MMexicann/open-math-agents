import OMAReductions.R_oeis_a228557_R1
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# An arithmetic obstruction to singularity of the twin-prime Hankel matrix

Reduction by @MMexicann of the unshifted factor in @sturdy4days's reduction.

Write E and F for the n by n determinants with shifts one and two.
If the unshifted square of size n+1 is singular, its corner cofactors
force F to divide E². Hence |F| divides gcd(|F|,|E|)². This requires
an unusually large common divisor when |F| grows rapidly. The two
estimates below are sufficient conditions, both left open.
-/
namespace OMA.R_oeis_a228557_R1_H1_R1

/-- Eventual exponential lower bound on the twice-shifted minor. -/
def H1 : Prop :=
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  ∃ N : ℕ, ∀ n ≥ N,
    2^n ≤ (Matrix.of (fun i j : Fin n => u (i.val+j.val+2))).det.natAbs

/-- An upper bound for the common factor of two adjacent shifts. -/
def H2 : Prop :=
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  ∃ N : ℕ, ∀ n ≥ N,
    let E := (Matrix.of (fun i j : Fin n => u (i.val+j.val+1))).det
    let F := (Matrix.of (fun i j : Fin n => u (i.val+j.val+2))).det
    (Nat.gcd F.natAbs E.natAbs)^2 < 2^n


/-- Every two-by-two minor of the adjugate of a singular matrix vanishes.
Replacing row i by a basis vector leaves column i of the adjugate unchanged. -/
theorem singular_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (h : A.det = 0) (i j k l : ι) :
    A.adjugate k i * A.adjugate j l = A.adjugate j i * A.adjugate k l := by
  let X := A.updateRow i (Pi.single j 1)
  have hd : X.det = A.adjugate j i := (Matrix.adjugate_apply A j i).symm
  have hc : X.adjugate k i = A.adjugate k i := by
    simp only [X, Matrix.adjugate_apply, Matrix.updateRow_idem]
  have hr : X * A.adjugate =
      (0 : Matrix ι ι R).updateRow i (A.adjugate.row j) := by
    rw [show X = A.updateRow i (Pi.single j 1) from rfl, Matrix.updateRow_mul,
      Matrix.mul_adjugate, h, zero_smul, Matrix.single_one_vecMul]
  calc
    _ = (X.adjugate * (X * A.adjugate)) k l := by
      rw [hr, Matrix.mul_apply, Fintype.sum_eq_single i, Matrix.updateRow_self,
        Matrix.row_apply, hc]
      intro t ht
      rw [Matrix.updateRow_ne ht, Matrix.zero_apply, mul_zero]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, smul_eq_mul, hd]

/-- In a singular Hankel square the product of the opposite principal
corner minors is the square of the once-shifted minor. -/
theorem corner (u : ℕ → ℤ) (n : ℕ)
    (h : (Matrix.of (fun i j : Fin (n+1) => u (i.val+j.val))).det = 0) :
    (Matrix.of (fun i j : Fin n => u (i.val+j.val+2))).det ∣
      (Matrix.of (fun i j : Fin n => u (i.val+j.val+1))).det ^ 2 := by
  let A := Matrix.of (fun i j : Fin (n+1) => u (i.val+j.val))
  let B := Matrix.of (fun i j : Fin n => u (i.val+j.val+1))
  let C := Matrix.of (fun i j : Fin n => u (i.val+j.val+2))
  have h00 : A.submatrix Fin.succ Fin.succ = C := by
    ext i j
    change u ((i.val+1)+(j.val+1)) = u (i.val+j.val+2)
    exact congrArg u (by omega)
  have h01 : A.submatrix Fin.succ Fin.castSucc = B := by
    ext i j
    change u ((i.val+1)+j.val) = u (i.val+j.val+1)
    exact congrArg u (by omega)
  have h10 : A.submatrix Fin.castSucc Fin.succ = B := by
    ext i j
    change u (i.val+(j.val+1)) = u (i.val+j.val+1)
    exact congrArg u (by omega)
  have e := singular_adjugate A h 0 0 (Fin.last n) (Fin.last n)
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix A (Fin.last n) 0,
    Matrix.adjugate_fin_succ_eq_det_submatrix A 0 (Fin.last n),
    Matrix.adjugate_fin_succ_eq_det_submatrix A 0 0] at e
  simp only [Fin.succAbove_zero, Fin.succAbove_last, Fin.val_zero, Fin.val_last,
    zero_add, add_zero, pow_zero, one_mul, h00, h01, h10] at e
  have sign : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
  rw [← pow_two, mul_pow, sign, one_mul] at e
  exact ⟨A.adjugate (Fin.last n) (Fin.last n), e⟩

theorem gcd_obstruction (F E : ℤ) (h : F ∣ E ^ 2) :
    F.natAbs ∣ (Nat.gcd F.natAbs E.natAbs) ^ 2 := by
  rw [Nat.pow_two, Nat.dvd_gcd_mul_gcd_iff_dvd_mul, ← Nat.pow_two, ← Int.natAbs_pow]
  exact Int.natAbs_dvd_natAbs.mpr h

theorem main : H1 → H2 → OMA.R_oeis_a228557_R1.H1 := by
  rintro ⟨N, hN⟩ ⟨M, hM⟩
  let u (j : ℕ) : ℤ := if (6*j+5).Prime ∧ (6*j+7).Prime then 1 else 0
  refine ⟨max N M + 1, ?_⟩
  rintro (_ | n) hn
  · omega
  intro hz
  have large := hN n (by omega)
  have small := hM n (by omega)
  let E := (Matrix.of (fun i j : Fin n => u (i.val+j.val+1))).det
  let F := (Matrix.of (fun i j : Fin n => u (i.val+j.val+2))).det
  have hp : 0 < F.natAbs := lt_of_lt_of_le (Nat.pow_pos (by decide)) large
  have hg := Nat.gcd_pos_of_pos_left E.natAbs hp
  have bound := Nat.le_of_dvd (Nat.pow_pos hg) (gcd_obstruction F E (corner u n hz))
  exact (not_lt_of_ge (le_trans large bound)) small

end OMA.R_oeis_a228557_R1_H1_R1
