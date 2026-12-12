import Mathlib

/-!
# Representation of Dirac-delta distribution in subspace of functions

Source: https://mathoverflow.net/questions/481899
Credit: @MMexicann

We disprove the proposed linear estimate even for the specific nonnegative
ridge functions in the edit. The negative answer uses one fixed infinite
sequence on the closed unit square, in dimension two, evaluated at the origin.
Thus even a constant allowed to depend on this whole sequence cannot work
uniformly for its initial segments. The two components of a direction satisfy
the Euclidean unit equation. Independence is in L², expressed by the positive
definiteness of the integrated square of a linear combination.
-/

namespace OMA.S_mo_481899

open MeasureTheory Set

noncomputable section

abbrev Plane := ℝ × ℝ

def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

def ridge (u : Plane) (t : ℝ) (z : Plane) : ℝ :=
  max (u.1 * z.1 + u.2 * z.2 + t) 0

def combination (φ : ℕ → Plane → ℝ) {n : ℕ} (c : Fin n → ℝ) (z : Plane) : ℝ :=
  ∑ i, c i * φ i.val z

def IndependentL2 (φ : ℕ → Plane → ℝ) (n : ℕ) : Prop :=
  ∀ c : Fin n → ℝ, (∫ z in square, (combination φ c z)^2) = 0 → c = 0

def Represents (φ : ℕ → Plane → ℝ) (n : ℕ) (w : Plane → ℝ) : Prop :=
  (∃ c : Fin n → ℝ, w = combination φ c) ∧
  ∀ i : Fin n, (∫ z in square, φ i.val z * w z) = φ i.val (0,0)

theorem main : ∃ (u : ℕ → Plane) (t : ℕ → ℝ) (w : ℕ → Plane → ℝ),
    (∀ i, (u i).1 ^ 2 + (u i).2 ^ 2 = 1) ∧ Function.Injective u ∧
    Function.Injective t ∧
    let φ := fun i => ridge (u i) (t i)
    (∀ i, Continuous (φ i) ∧ (∀ z, 0 ≤ φ i z) ∧ IntegrableOn (fun z => φ i z ^ 2) square) ∧
    (∀ n, IndependentL2 φ (n+1) ∧ Represents φ (n+1) (w n) ∧
      ((n : ℝ) + 1)^3 ≤ ∫ z in square, (w n z)^2) ∧
    ¬ ∃ C : ℝ, ∀ n : ℕ, (∫ z in square, (w n z)^2) ≤ C * ((n : ℝ) + 1) := by
  sorry

end

end OMA.S_mo_481899
