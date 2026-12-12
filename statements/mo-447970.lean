import Mathlib

/-!
# Leftover rectangles in a semicircle

Source: https://mathoverflow.net/questions/447970 (Dan)
Credit: @MMexicann

This addresses the explicit request for an asymptotic expression for f(n) in
the section "Expressing the problem in terms of a sequence". The question
defines f using the successive largest roots. The separate belief about
optimality among arbitrary packings is not assumed here.

Divide all lengths by the radius R = √(2n/π). If the previous normalized
height is h, the next is y, and the original upper right abscissa is α,
then α = R √(1-y²). Thus 2αR(y-h) = 1 becomes
(y-h) √(1-y²) = π/(4n). The largest admissible α corresponds to the
least y in [h,1]. We start at height zero. As α is the upper right
abscissa of a rectangle centered on the axis, only α > 0 is admissible.
-/

namespace OMA.S_mo_447970

noncomputable def width (y : ℝ) : ℝ := Real.sqrt (1 - y ^ 2)

def roots (u h : ℝ) : Set ℝ :=
  {y | y ∈ Set.Icc h 1 ∧ (y - h) * width y = u}

/-- The height reached after k successful steps of the largest-root rule. -/
def reached (u : ℝ) : ℕ → ℝ → Prop
  | 0, y => y = 0
  | k + 1, y => ∃ h, reached u k h ∧ IsLeast (roots u h) y

def lengths (n : ℕ) : Set ℕ :=
  {k | ∃ y, reached (Real.pi / (4 * n)) k y}

/-- Number of leftover rectangles, n minus the number of terms in the sequence. -/
noncomputable def f (n : ℕ) : ℕ := n - sSup (lengths n)

/-- The sequence terminates and f(n) = (log n)/6 + O(1). -/
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (lengths n).Finite ∧ |(f n : ℝ) - Real.log n / 6| ≤ C := by
  sorry

end OMA.S_mo_447970
