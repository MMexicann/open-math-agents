import Mathlib
/-!
# Stability for the fourth powers of oscillatory integrals

Source: https://mathoverflow.net/questions/64693
Credit: @MMexicann

As suggested by the requested L⁴ consequence, we interpret the question
about C times the decay rate as a uniform upper bound on the absolute
difference. An exact identity with a universal nonzero coefficient could
not hold on the t = 0 slice. We prove the estimate even at low frequencies
using the equivalent weight 1 + |t| + ‖x‖. We integrate with respect to
Lebesgue measure on the product of the spatial plane and the time line.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace OMA.S_mo_64693

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def phase (e s : ℝ) (y : Plane) : ℝ :=
  ‖y‖ ^ 2 / 2 + e * (‖y‖ ^ 2) ^ 2 / 8 + s * (‖y‖ ^ 2) ^ 3

def osc (e s : ℝ) (x : Plane) (t : ℝ) (f : Plane → ℂ) : ℂ :=
  ∫ y, Complex.exp (↑(-(inner ℝ x y + t * phase e s y)) * Complex.I) * f y

def fourth (f : Plane → ℂ) (e s : ℝ) (z : Plane × ℝ) : ℝ :=
  ‖osc e s z.1 z.2 f‖ ^ 4

theorem main : ∀ (R₁ : ℝ), 0 < R₁ → ∀ f : Plane → ℂ,
    ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball (0 : Plane) R₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
      (∀ z : Plane × ℝ, |fourth f e 0 z - fourth f e (e ^ 2) z| ≤
        C * e ^ 2 / (1 + |z.2| + ‖z.1‖) ^ 4) ∧
      Integrable (fourth f e 0) ∧ Integrable (fourth f e (e ^ 2)) ∧
      |(∫ z, fourth f e 0 z) - (∫ z, fourth f e (e ^ 2) z)| ≤ C * e ^ 2 := by
  sorry

end

end OMA.S_mo_64693
