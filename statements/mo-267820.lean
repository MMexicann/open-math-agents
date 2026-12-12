import Mathlib

/-!
# Does every non-Hausdorff manifold admit a metric tensor of a prescribed signature?

Source: https://mathoverflow.net/questions/267820
Credit: @MMexicann

We answer the global-existence question in the title negatively, in every positive
dimension. We use the two-chart definition of a smooth manifold. The space is covered
by open embeddings from Euclidean space and both coordinate changes are smooth on
their open domains. No Hausdorff requirement is included.

A metric of any signature would have continuous symmetric nondegenerate bilinear
coefficients in these charts, related by pullback on the overlap. We rule out even
this continuous version. This concerns existence of the tensor, independently of
whether the topology from a length pseudometric agrees with the manifold topology.
-/

namespace OMA.S_mo_267820

open Set Topology
open scoped ContDiff

/-- A real coordinate space of dimension n+1. -/
abbrev Model (n : ℕ) := ℝ × (Fin n → ℝ)

/-- The domain, expression, and smoothness of one change of coordinates.
The maps i and j are inverse charts. -/
def SmoothChange {n : ℕ} {M : Type} (i j : Model n → M) (h : Model n → Model n) : Prop :=
  (∀ x, i x ∈ range j → j (h x) = i x) ∧ ContDiffOn ℝ ∞ h (i ⁻¹' range j)

/-- Two inverse charts covering the space with smooth coordinate changes both ways. -/
def SmoothAtlas {n : ℕ} {M : Type} [TopologicalSpace M]
    (i j : Model n → M) (h k : Model n → Model n) : Prop :=
  IsOpenEmbedding i ∧ IsOpenEmbedding j ∧ range i ∪ range j = univ ∧
  SmoothChange i j h ∧ SmoothChange j i k

abbrev Tensor (n : ℕ) := Model n → Model n →L[ℝ] Model n →L[ℝ] ℝ

/-- Continuous, symmetric and nondegenerate local coefficients. -/
def LocalMetric {n : ℕ} (g : Tensor n) : Prop :=
  (∀ u v, Continuous (fun x => g x u v)) ∧
  (∀ x u v, g x u v = g x v u) ∧
  (∀ x u, (∀ v, g x u v = 0) → u = 0)

/-- Existence of local coefficients obeying the metric tensor transformation law. -/
def AdmitsMetric {n : ℕ} {M : Type} (i j : Model n → M) (h : Model n → Model n) : Prop :=
  ∃ g f : Tensor n, LocalMetric g ∧ LocalMetric f ∧
    ∀ x, i x ∈ range j → ∀ u v,
      g x u v = f (h x) (fderiv ℝ h x u) (fderiv ℝ h x v)

theorem main : ∀ n : ℕ, ∃ (M : Type) (τ : TopologicalSpace M)
    (i j : Model n → M) (h k : Model n → Model n),
    SecondCountableTopology M ∧ T1Space M ∧ IsConnected (univ : Set M) ∧ ¬ T2Space M ∧
    SmoothAtlas i j h k ∧ ¬ AdmitsMetric i j h := by
  sorry

end OMA.S_mo_267820
