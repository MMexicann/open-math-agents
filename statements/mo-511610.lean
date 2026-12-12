import Mathlib

/-!
# Regularization by a maximal monotone sum

Source: https://mathoverflow.net/questions/511610
Credit: @MMexicann

We give a sufficient condition for sums, including unbounded perturbations.
For the literal initial data in the question no extra condition is needed.
The second alternative addresses the smoothing question even from the
closure of the domain. Both conclusions hold at every positive time.
We use BV forcing, which includes absolutely continuous forcing.

The two tests in EnergyTest involve only the graph. The first controls
the energy by radial work up to a constant. The second asks for supporting
slopes with arbitrarily large work at large speeds. For a subdifferential
plus a linear operator, take the convex potential (shifted to be nonnegative)
as energy and the subgradient part as supporting slope. For instance, for
a strongly convex potential minimized at zero with minimum zero, and linear
monotone B, the first test follows by absorbing R times the norm into the
quadratic surplus. The second holds if the subgradient a has nonnegative
inner product with Bx and ‖Bx‖ ≤ M (1 + ‖a‖). Neither boundedness of B on
the ambient space nor a power law for slope growth is required.

We use the implicit Euler definition of generalized solutions. At any positive
time t their values are limits of the endpoints on uniform partitions of [0,t]
with right endpoint samples of the forcing. Only this endpoint convergence is
needed. We quantify over every such limit and even allow arbitrary starting
points in the energy alternative. No existence of a limit outside the closure
of the domain is asserted.
-/

open Filter Topology
open scoped InnerProductSpace

namespace OMA.S_mo_511610

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Graph (H : Type*) := H → H → Prop

def graphSum (A B : Graph H) : Graph H :=
  fun x v => ∃ a b, A x a ∧ B x b ∧ v = a + b

def MaxMono (G : Graph H) : Prop :=
  (∀ x v y w, G x v → G y w → 0 ≤ ⟪v-w, x-y⟫_ℝ) ∧
  ∀ x v, (∀ y w, G y w → 0 ≤ ⟪v-w, x-y⟫_ℝ) → G x v

def EnergyTest (G : Graph H) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ (E : H → ℝ) (z : H) (C : ℝ),
    (∀ x v, G x v → 0 ≤ E x ∧
      ∀ r : H, ‖r‖ ≤ R → E x ≤ C + ⟪v-r,x-z⟫_ℝ) ∧
    ∀ L : ℝ, ∃ K : ℝ, ∀ x v, G x v → K < ‖v‖ → ∃ a : H,
      (∀ y w, G y w → E x + ⟪a,y-x⟫_ℝ ≤ E y) ∧ L + R * ‖a‖ ≤ ⟪a,v⟫_ℝ

/-- Bounded variation on [0,t], using a real control function. One can take
the accumulated total variation up to s as V s. -/
def BV (f : ℝ → H) (t : ℝ) : Prop :=
  ∃ V : ℝ → ℝ, ∀ s r, 0 ≤ s → s ≤ r → r ≤ t → ‖f r - f s‖ ≤ V r - V s

/-- Discrete positions and operator values are indexed from 0 to N.
Only positions are required at index zero. -/
def Mesh (G : Graph H) (x : H) (h : ℝ) (N : ℕ) (u v g : ℕ → H) : Prop :=
  u 0 = x ∧ ∀ i < N, G (u (i+1)) (v (i+1)) ∧
    u i = u (i+1) + h • (v (i+1) - g (i+1))

def EulerLimit (G : Graph H) (f : ℝ → H) (x : H) (t : ℝ) (y : H) : Prop :=
  ∃ u v : ℕ → ℕ → H,
    (∀ n : ℕ, let h := t / ((n:ℝ)+2);
              Mesh G x h (n+2) (u n) (v n) (fun i => f (i*h))) ∧
    Tendsto (fun n => u n (n+2)) atTop (𝓝 y)

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A B : Graph H), MaxMono (graphSum A B) →
    ∀ (x : H), ((∃ v, graphSum A B x v) ∨ EnergyTest (graphSum A B)) →
    ∀ (f : ℝ → H) (t : ℝ), 0 < t → BV f t →
      ∀ y, EulerLimit (graphSum A B) f x t y → ∃ v, graphSum A B y v := by
  sorry

end OMA.S_mo_511610


