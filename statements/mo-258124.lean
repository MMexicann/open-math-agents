import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Elementary factorizations over a polynomial ring with division-ring coefficients

Source: https://mathoverflow.net/questions/258124
Credit: @Mmexicann
-/

namespace OMA.S_mo_258124

/-- Polynomials with coefficients in `D` in `n` commuting central variables. -/
abbrev CentralPolynomial (D : Type*) [Semiring D] (n : ℕ) := AddMonoidAlgebra D (Fin n →₀ ℕ)

/-- An elementary matrix adds a multiple of one row to a different row. -/
def IsElementary {R : Type*} [Ring R] {m : ℕ} (T : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (i j : Fin m) (r : R), i ≠ j ∧ T = 1 + Matrix.single i j r

/-- The source embeds a unit `u` as `diag(u, 1, …, 1)`. It asks whether this
factorization holds for every matrix size greater than two. -/
theorem main :
    ∀ (D : Type*) [DivisionRing D] (n m : ℕ), 2 < m →
    ∀ X : (Matrix (Fin m) (Fin m) (CentralPolynomial D n))ˣ,
      ∃ (u : (CentralPolynomial D n)ˣ)
        (factors : List (Matrix (Fin m) (Fin m) (CentralPolynomial D n))),
        (∀ T ∈ factors, IsElementary T) ∧
        X.val = Matrix.diagonal (fun i : Fin m => if i.val = 0 then u.val else 1) * factors.prod := by
  sorry

end OMA.S_mo_258124
