import Mathlib

/-!
# Location of the endpoints of two parametric curves

Source: https://mathoverflow.net/questions/289250
Credit: @MMexicann

We take r = 0.2 as in the two displayed systems, with a common w, μ and Δ.
Use t = cot θ as the parameter. Since Δ runs from 0 to π/12, the first
initial cotangent a runs over [1/√3, 1], and the second initial cotangent
is 1/a by complementarity. Both terminal cotangents are zero. The change
of variable is smooth with nonzero derivative throughout these intervals.
Write c = 1/μ², ranging over (0,1), and (α,β) for the coefficients of
r/cos² θ and r/sin² θ in the first denominator. Thus (α,β) is (1,c)
or (c,1), and the second denominator uses just β r/sin² θ.

With A = (1-x)t + (1-y), the second numerator is sin θ times
A + 1 - 2t. Factoring sin³ θ / r out of κ leaves exactly the maximum
below. This gives its continuous interpretation at θ = π/2 as well.
Since dt/dθ = -1/sin² θ, dx/dt = sin³ θ / κ and dy/dt = -t dx/dt.
We state both of the proposed endpoint comparisons.
-/

namespace OMA.S_mo_289250

noncomputable section

def speed (A t α β : ℝ) : ℝ :=
  (1 / 5) / max (A * t^2 / (α + β * t^2)) ((A + 1 - 2*t)/β)

def supportGap (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - x t) * t + (1 - y t)

def IsCurve (w a α β : ℝ) (x y : ℝ → ℝ) : Prop :=
  x a = w ∧ y a = w ∧
  ∀ t ∈ Set.Icc 0 a,
    let A := supportGap x y t
    0 < max (A * t^2 / (α + β * t^2)) ((A + 1 - 2*t)/β) ∧
    HasDerivWithinAt x (speed A t α β) (Set.Icc 0 a) t ∧
    HasDerivWithinAt y (-t * speed A t α β) (Set.Icc 0 a) t

theorem main : ∀ (w a c : ℝ), 1 / 2 ≤ w → w ≤ 1 →
    0 < a → 1 ≤ 3 * a^2 → a ≤ 1 → 0 < c → c < 1 →
    ∀ x₁ y₁ x₂ y₂ : ℝ → ℝ,
      IsCurve w a 1 c x₁ y₁ → IsCurve w (1/a) c 1 x₂ y₂ →
      (x₁ 0 = x₂ 0 → y₂ 0 < y₁ 0) ∧ (y₁ 0 = y₂ 0 → x₂ 0 < x₁ 0) := by
  sorry

end

end OMA.S_mo_289250
