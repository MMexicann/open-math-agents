import Mathlib

/-!
# Deduce global estimate from scaling-invariant local estimate

Source: https://mathoverflow.net/questions/152938
Credit: @mmexicann

We ask the displayed yes/no question. The constant may depend on the
manifold, the form degree and H, but must work for all forms. Following
"for every x ... for sufficiently small σ", the cutoff may depend on the
point and on the form.

We present the manifold as an open set U in a smooth Riemannian manifold M.
This is general (take U = univ). The ambient and intrinsic open balls centred
at x in U agree for all sufficiently small radii. Indeed every curve from x
shorter than the distance to the complement stays in U. The same applies
to the corresponding restricted Riemannian volume.
-/

noncomputable section

open Bundle Manifold MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

namespace OMA.S_mo_152938

/-- Riemannian volume in its intrinsic metric definition, normalized Hausdorff
measure. Mathlib uses powers of diameters, so its dimensional factor is the
Euclidean volume of a ball of diameter one. -/
def riemVol (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Type) [EMetricSpace M] [MeasurableSpace M] [BorelSpace M] : Measure M :=
  (volume (Metric.ball (0 : E) (1 / 2))) • (μH[Module.finrank ℝ E] : Measure M)

section Forms

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type} [EMetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- A differential q-form is a field of alternating q-linear forms.
We use its pointwise operator norm (comass). Smoothness on U is tested
by evaluating on arbitrary smooth local vector fields. The values of
the field outside U are immaterial. -/
def SmoothFormOn (U : Set M) {q : ℕ}
    (T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ V : Set M, IsOpen V → V ⊆ U →
    ∀ v : Fin q → (x : M) → TangentSpace 𝓘(ℝ, E) x,
      (∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (v i)) V) →
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ T x (fun i ↦ v i x)) V

end Forms

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (M : Type) [EMetricSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
      [IsRiemannianManifold 𝓘(ℝ, E) M]
      (U : Set M), IsOpen U → ¬ IsCompact U → riemVol E M U < ⊤ →
    ∀ (q : ℕ) (H : ℝ), 0 < H → ∃ C : ℝ,
      ∀ T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℝ, SmoothFormOn U T →
        (∀ x ∈ U, ∃ δ : ℝ, 0 < δ ∧
          ∀ σ : ℝ, 0 < σ → σ < δ →
            ENNReal.ofReal (σ ^ ((q : ℤ) - (Module.finrank ℝ E : ℤ))) *
              (∫⁻ y in U ∩ {y | edist y x < ENNReal.ofReal σ}, ‖T y‖ₑ ∂riemVol E M)
              < ENNReal.ofReal H) →
        (∫⁻ y in U, ‖T y‖ₑ ∂riemVol E M) < ENNReal.ofReal C := by
  sorry

end OMA.S_mo_152938
end

