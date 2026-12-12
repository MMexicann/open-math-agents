import Mathlib

/-!
# Conservative solution maps of an autonomous ODE

Source: https://mathoverflow.net/questions/449400
Credit: @MMexicann

The question asks for conditions on the generator ensuring conservativity at each
forward time. We give an exact criterion for all times simultaneously. The test
only involves derivatives of the vector field at points on one trajectory, with
no derivatives of the solution map. By autonomy the initial point can itself
be any earlier point on the trajectory.

On Euclidean space we use the equivalent potential formulation of conservativity.
The fundamental theorem of line integrals gives the vanishing of the circulation
on each piecewise smooth closed path. Conversely, vanishing on closed paths makes
integration from a fixed base point path independent, giving a potential.
-/

open Set
open scoped ContDiff

namespace OMA.S_mo_449400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A forward solution starting at `x`. Only its values for nonnegative times matter. -/
def Solves (F : E → E) (x : E) (z : ℝ → E) : Prop :=
  z 0 = x ∧ ∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Ici 0) t

/-- Smooth vector field with its jointly smooth, unique global forward flow. -/
def Flow (F : E → E) (Y : ℝ → E → E) : Prop :=
  ContDiff ℝ ∞ F ∧ ContDiffOn ℝ ∞ (Function.uncurry Y) (Ici 0 ×ˢ univ) ∧
  ∀ x, Solves F x (fun t => Y t x) ∧
    ∀ z, Solves F x z → EqOn z (fun t => Y t x) (Ici 0)

def Conservative [CompleteSpace E] (f : E → E) : Prop :=
  ∃ V : E → ℝ, ∀ x, HasGradientAt V (f x) x

theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), Flow F Y →
    ((∀ t ≥ 0, Conservative (Y t)) ↔
      (∀ x, IsSelfAdjoint (fderiv ℝ F x)) ∧
      ∀ x t, 0 ≤ t → Commute (fderiv ℝ F x) (fderiv ℝ F (Y t x))) := by
  sorry

end OMA.S_mo_449400

