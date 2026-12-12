import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# When do ordinary exponential modes survive on a time scale?

Source: https://mathoverflow.net/questions/431153 (alhal)
Credit: @MMexicann

The question asks for an example of a theorem of both ordinary and discrete
calculus whose direct formulation works only on special time sets. We exhibit
one such theorem and specify all the time sets on which it holds. The ordinary
exponential with any nonzero real exponent solves a homogeneous scalar
constant-coefficient equation. Its coefficient may depend on the time scale.
This concerns restriction of the usual function, with no change of exponential.

Time scales are nonempty closed subsets of the real line. Use the standard
dense-point and scattered-point characterizations of the Hilger derivative.
-/

namespace OMA.S_mo_431153

open Set

/-- The forward jump, fixed at a maximum. -/
noncomputable def jump (T : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if ∃ y ∈ T, x < y then sInf (T ∩ Ioi x) else x

/-- On T, this excludes exactly a maximum isolated from the left. -/
def Active (T : Set ℝ) (x : ℝ) : Prop :=
  (∃ y ∈ T, x < y) ∨ AccPt x (Filter.principal T)

/-- At a dense point take the derivative along T. At a forward gap use the secant. -/
def HasDelta (T : Set ℝ) (f : ℝ → ℝ) (x v : ℝ) : Prop :=
  if jump T x = x then HasDerivWithinAt f v T x
  else ContinuousWithinAt f T x ∧ f (jump T x) - f x = v * (jump T x - x)

/-- One scalar works at every point of the derivative domain. -/
def Eigen (T : Set ℝ) (c : ℝ) : Prop :=
  ∃ r : ℝ, ∀ x ∈ T, Active T x →
    HasDelta T (fun t => Real.exp (c * t)) x (r * Real.exp (c * x))

/-- Between any two points the scale runs in steps of h, with no missing steps. -/
def Grid (T : Set ℝ) (h : ℝ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y →
    ∃ n : ℕ, y = x + (n : ℝ) * h ∧ ∀ k : ℕ, k ≤ n → x + (k : ℝ) * h ∈ T

/-- An explicit example answering the question, with an exact validity criterion. -/
theorem main : ∀ c : ℝ, c ≠ 0 →
    (∀ T : Set ℝ, T.Nonempty → IsClosed T →
      (Eigen T c ↔ T.OrdConnected ∨ ∃ h : ℝ, 0 < h ∧ Grid T h)) ∧
    Eigen univ c ∧ Eigen (range ((↑) : ℤ → ℝ)) c ∧ ¬ Eigen {0, 1, 3} c := by
  sorry

end OMA.S_mo_431153
