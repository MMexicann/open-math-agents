import Mathlib

/-!
# Some constants in Martingale Stein inequality

Source: https://mathoverflow.net/questions/106255
Credit: @MMexicann

We negate both proposed positive linear lower bounds on the optimal constants.
A lower bound on the best constant is equivalently a lower bound on every
admissible nonnegative constant. The inequalities defining admissibility are
written after raising both sides to the norm exponent, with explicit finiteness
of the moments. For the first inequality this replaces the square root and
p-th power by the (p/2)-th power of the sum of squares.

The first n terms of a sequence indexed from zero are used. F is any increasing
filtration of sub-σ-algebras. We allow all probability spaces, including the
standard ones in the question. The estimates in the proof work separately on
each space and uniformly in the length and filtration.
-/

namespace OMA.S_mo_106255

open MeasureTheory
open scoped ENNReal

noncomputable section

def energy (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, u k ^ 2

def Bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p C : ℝ)
    (out inp : Ω → ℝ) : Prop :=
  Integrable out μ ∧ Integrable inp μ ∧ (∫ x, out x ∂μ) ≤ C ^ p * ∫ x, inp x ∂μ

def Stein (p C : ℝ) : Prop :=
  ∀ (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω), Monotone F → (∀ k, F k ≤ m) →
    ∀ (n : ℕ) (f : ℕ → Ω → ℝ), (∀ k < n, MemLp (f k) (ENNReal.ofReal p) μ) →
      Bound μ p C
        (fun x => energy (fun k => (μ[f k | F k]) x) n ^ (p/2))
        (fun x => energy (fun k => f k x) n ^ (p/2))

def Pair (q C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ), MemLp f (ENNReal.ofReal (2*q)) μ → MemLp g (ENNReal.ofReal (2*q)) μ →
      Bound μ q C
        (fun x => (f x ^ 2 + (∫ y, g y ∂μ)^2) ^ q)
        (fun x => (f x ^ 2 + g x ^ 2) ^ q)

def LinearLower (B : ℝ → ℝ → Prop) (a : ℝ) : Prop :=
  ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ p : ℝ, 0 < p - a → p - a < δ →
    ∀ C : ℝ, 0 ≤ C → B p C → 1 + M * (p - a) ≤ C

theorem main : (¬ LinearLower Stein 2) ∧ (¬ LinearLower Pair 1) := by
  sorry

end

end OMA.S_mo_106255
