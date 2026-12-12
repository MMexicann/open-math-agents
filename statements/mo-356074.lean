import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Sufficient conditions for constant solutions

Source: https://mathoverflow.net/questions/356074 (L.F. Cavenaghi)
Credit: @MMexicann

We take the nontrivial meaning of constancy on a subset in the edit and discussion,
namely constancy on a set with nonempty interior. The literal singleton version holds
for every function. A condition on f alone must work for all positive smooth B.

The negative answer can be stated pointwise in f. For *each* f admitting any pair
(u,B), there is a pair for the very same f with u nonconstant on every nonempty open
set. This rules out every sufficient condition on f with a nonvacuous instance.
-/

namespace OMA.S_mo_356074

open scoped ContDiff Manifold Topology Laplacian

/-- All the sign, regularity and equation requirements on a solution pair. -/
def Admissible (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (D : (M → ℝ) → M → ℝ) (f u B : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ B ∧
  (∀ x, u x < 0) ∧ (∀ x, 0 < B x) ∧ (∀ x, D u x + f x * u x = B x)

/-- Every realizable f has a counterexample to local constancy. -/
def NoCriterion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (D : (M → ℝ) → M → ℝ) : Prop :=
  ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f → (∃ z, f z = 0) →
    (∃ u B, Admissible E D f u B) →
    ∃ v C, Admissible E D f v C ∧
      ∀ s : Set M, IsOpen s → s.Nonempty → ∃ x ∈ s, ∃ y ∈ s, v x ≠ v y

abbrev LBModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def lbPartial {n : ℕ} (i : Fin n) (v : LBModel n → ℝ) (x : LBModel n) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))

noncomputable def lbFlux {n : ℕ} (A : LBModel n → Matrix (Fin n) (Fin n) ℝ)
    (ρ : LBModel n → ℝ) (i : Fin n) (v : LBModel n → ℝ) (x : LBModel n) : ℝ :=
  ∑ j, (ρ x * A x i j) * lbPartial j v x

noncomputable def lbLocal {n : ℕ} (A : LBModel n → Matrix (Fin n) (Fin n) ℝ)
    (ρ : LBModel n → ℝ) (v : LBModel n → ℝ) (x : LBModel n) : ℝ :=
  (ρ x)⁻¹ * ∑ i, lbPartial i (lbFlux A ρ i v) x

/-- Coordinate definition of Δ = div grad. In each chart A is the inverse metric
and ρ is the positive Riemannian volume density. The formula holds throughout
the chart for the same global operator on all smooth scalar functions. -/
def IsLaplaceBeltrami (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (LBModel n) M]
    (D : (M → ℝ) → M → ℝ) : Prop :=
  ∀ p : M, let e := chartAt (LBModel n) p
    ∃ (A : LBModel n → Matrix (Fin n) (Fin n) ℝ) (ρ : LBModel n → ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) e.target) ∧
      ContDiffOn ℝ ∞ ρ e.target ∧
      (∀ z ∈ e.target, (A z).PosDef ∧ 0 < ρ z ∧ (ρ z)^2 * (A z).det = 1) ∧
      ∀ v, ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ v →
        ∀ x ∈ e.source, D v x = lbLocal A ρ (v ∘ e.symm) (e x)

theorem main :
    (∀ n : ℕ, NoCriterion (LBModel n) (fun v : LBModel n → ℝ => Δ v)) ∧
    (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (LBModel n) M] [IsManifold 𝓘(ℝ,LBModel n) ∞ M]
        (D : (M → ℝ) → M → ℝ), IsLaplaceBeltrami n D → NoCriterion (LBModel n) D) := by
  sorry

end OMA.S_mo_356074
