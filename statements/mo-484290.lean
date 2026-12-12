import Mathlib

/-!
# Products of first Hermite functions of Gaussian variables

Source: https://mathoverflow.net/questions/484290
Credit: @MMexicann

We answer the upper-bound alternative, including the spatial integral from Edit 1.
Here v denotes a variance. A product of 2n linear factors scales as v^n.
We include a counterexample to the proposed v^(2n) upper bound. Squaring the
moment yields the requested v^(2n) in the integrated estimate, with an absolute
exponential factor, uniformly in the dimension. The spatial estimate applies
whenever the displayed integral is defined. Indeed the proof shows integrability
for every a.e. measurable integrand on the compact domain by a pointwise bound.
The unrestricted Lean inequality also covers the convention that a nonintegrable
function has integral zero. No sample path regularity is needed.

An independent odd block is represented by splitting the vector into two
independent subvectors of odd and complementary size. We do not assume the
pointwise comparison suggested as a possible method in Edit 2.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace OMA.S_mo_484290

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def psi (x : ℝ) : ℝ := x * Real.exp (-(x^2) / 2)

noncomputable def hermiteMoment {ι : Type*} [Fintype ι] (P : Measure Ω) (X : ι → Ω → ℝ) :=
  ∫ ω, ∏ i, psi (X i ω) ∂P

abbrev Space (d : ℕ) := Fin d → ℝ

/-- Finite-dimensional Gaussian laws with the prescribed stationary covariance.
The same nonnegative profile is used at every location and vanishes off the cube. -/
def GaussianField {d : ℕ} (P : Measure Ω) (Z : Space d → Ω → ℝ) (v : ℝ≥0)
    (f : Space d → ℝ) : Prop :=
  (∀ x, HasLaw (Z x) (gaussianReal 0 v) P) ∧
  (∀ (ι : Type) [Fintype ι] (x : ι → Space d),
    HasGaussianLaw (fun ω i => Z (x i) ω) P) ∧
  (∀ x y, covariance (Z x) (Z y) P = f (x-y)) ∧
  (∀ x, 0 ≤ f x) ∧ (∀ x, (∃ i, 1 < |x i|) → f x = 0)

noncomputable def spatialMoment {d : ℕ} (n : ℕ) (P : Measure Ω)
    (Z : Space d → Ω → ℝ) (W : Set (Space d)) :=
  ∫ x : Fin (2*n) → Space d in univ.pi (fun _ => W),
    hermiteMoment P (fun i => Z (x i)) ^ 2

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ), 0 < n → ∀ (X : Fin (2*n) → Ω → ℝ) (v : ℝ≥0)
        (w : Fin (2*n) → ℝ≥0),
        HasGaussianLaw (fun ω i => X i ω) P →
        (∀ i, HasLaw (X i) (gaussianReal 0 (w i)) P) →
        (∀ i, w i ≤ v) →
        |hermiteMoment P X| ≤ (8 : ℝ)^n * n.factorial * (v : ℝ)^n) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n : ℕ) (X : Fin (2*n) → Ω → ℝ),
        HasGaussianLaw (fun ω i => X i ω) P →
        (∀ i, ∫ ω, X i ω ∂P = 0) →
        ∀ s : Finset (Fin (2*n)), Odd s.card →
        IndepFun (fun ω (i : s) => X i ω) (fun ω (i : ↥(sᶜ)) => X i ω) P →
        hermiteMoment P X = 0) ∧
    (∀ C δ : ℝ, 0 < δ → ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧
      C * (v : ℝ)^2 < hermiteMoment (gaussianReal 0 v) (fun _ : Fin 2 => id)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (n d : ℕ), 0 < n →
        ∀ (Z : Space d → Ω → ℝ) (v : ℝ≥0) (f : Space d → ℝ),
        GaussianField P Z v f → ∀ W : Set (Space d), IsCompact W →
        spatialMoment n P Z W ≤ C^n * (n.factorial : ℝ)^2 *
          (volume.real W)^n * (v : ℝ)^(2*n)) := by
  sorry

end OMA.S_mo_484290

