import Mathlib

/-!
# An upper bound for a one-dimensional martingale transport problem

Source: https://mathoverflow.net/questions/144257
Credit: @mmexicann

The question requests an explicit function of the two density laws for
every real p ≥ 2. We give a family of such bounds, one for each R > 0.
The bound uses the second moment gap and excess p-moments outside [-R,R].
It is finite for finite p-moments, and for p = 2 its tail terms vanish.

Laws with densities are represented by probability measures absolutely
continuous with respect to Lebesgue measure. The conditional mean identity
is expressed in its integrated form, with all measurable tests for which
the tested increment is integrable. This follows by integrating the
density identity in the question, independently of the choice of density
on null sets. In particular no division by a zero marginal is needed.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace OMA.S_mo_144257

def MartingaleDensity (μ ν : Measure ℝ) (P : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ P ≪ volume ∧ P.map Prod.fst = μ ∧ P.map Prod.snd = ν ∧
  ∀ φ : ℝ → ℝ, Measurable φ →
    Integrable (fun z : ℝ × ℝ ↦ φ z.1 * (z.2 - z.1)) P →
    (∫ z, φ z.1 * (z.2 - z.1) ∂P) = 0

def squareMoment (x : ℝ) : ℝ := x ^ 2

/-- 2^p times the positive part of |x|^p - R^(p-2) x². -/
def excess (p R x : ℝ) : ℝ :=
  (2 * |x|)^2 * max ((2 * |x|) ^ (p - 2) - (2 * R) ^ (p - 2)) 0

/-- The estimate uses extended nonnegative reals to allow infinite moments. -/
def bound (p R : ℝ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  if Integrable squareMoment μ ∧ Integrable squareMoment ν ∧
      Integrable (excess p R) μ ∧ Integrable (excess p R) ν then
    ENNReal.ofReal ((2 * R) ^ (p - 2) * ((∫ y, squareMoment y ∂ν) - (∫ x, squareMoment x ∂μ)) +
      (∫ x, excess p R x ∂μ) + (∫ y, excess p R y ∂ν))
  else ⊤

theorem main : ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    μ ≪ volume → ν ≪ volume → ∀ p : ℝ, 2 ≤ p → ∀ R : ℝ, 0 < R →
    (⨆ P : Measure (ℝ × ℝ), ⨆ _ : MartingaleDensity μ ν P,
      ∫⁻ z, ENNReal.ofReal (|z.1 - z.2| ^ p) ∂P) ≤ bound p R μ ν := by
  sorry

end OMA.S_mo_144257
end
