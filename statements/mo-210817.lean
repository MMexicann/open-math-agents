import Mathlib

/-!
# Generalization of Pitt's theorem

Source: https://mathoverflow.net/questions/210817
Credit: @MMexicann

For each admissible set of exponents we ask whether essential boundedness
of the amplitude suffices. Failure is witnessed on an integrable input, so
the obstruction already occurs where the displayed integral makes sense.
The integral of `density p b f` is the weighted p-th power of the norm.

The second assertion gives a sufficient class of amplitudes. For any
finite sum of characters with normalized complex coefficients, the
ordinary Pitt estimate implies the estimate for the modified transform
with the same constant. We use its q-th power form on integrable inputs,
where the defining integral is unambiguous. Such an estimate gives the
usual continuous extension by density.
-/

namespace OMA.S_mo_210817

open MeasureTheory
open scoped ENNReal

noncomputable section

def phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

def kernel (α f : ℝ → ℂ) (x y : ℝ) : ℂ :=
  phase (-(x*y)) * α (x+y) * f y

def transform (α f : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y, kernel α f x y

def density (p b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ := ‖f x‖ ^ p * |x| ^ (b*p)

def character (r x : ℝ) : ℂ := phase (r*x)

def mixture {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ) (z : ℝ) : ℂ :=
  ∑ i, a i * character (r i) z

def PittBound (p q b K : ℝ) (α : ℝ → ℂ) : Prop :=
  ∀ f : ℝ → ℂ, Integrable f → Integrable (density p b f) →
    Integrable (density q (1 - 1/p - 1/q - b) (transform α f)) ∧
    (∫ x, density q (1 - 1/p - 1/q - b) (transform α f) x) ≤
      K * (∫ y, density p b f y) ^ (q/p)

theorem main : ∀ (p q b : ℝ), 1 < p → p ≤ q → 0 < b → b < (p-1)/p →
    1 - 1/p - 1/q - b < 0 →
    (∃ (α f : ℝ → ℂ), MemLp α ∞ volume ∧ Integrable f ∧
      Integrable (density p b f) ∧ (∀ x, Integrable (kernel α f x)) ∧
      ¬ Integrable (density q (1 - 1/p - 1/q - b) (transform α f))) ∧
    (∀ (n : ℕ) (a : Fin n → ℂ) (r : Fin n → ℝ), (∑ i, ‖a i‖) = 1 →
      MemLp (mixture a r) ∞ volume ∧
      ∀ K : ℝ, PittBound p q b K 1 → PittBound p q b K (mixture a r)) := by
  sorry

end

end OMA.S_mo_210817
