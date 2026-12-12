import Mathlib

/-!
# Union of Stone–Čech remainders

Source: https://mathoverflow.net/questions/92320 (Douglas Somerset)
Credit: @MMexicann

We test the proposed description of the maximal ideal space by a quotient of
the absolute. As x is in X and the intended remainder is that of X without x,
the punctured compactification in the question is read as β(X ∖ {x}).
We give the precise condition for this construction, including the obstruction
from isolated points. It applies in particular to the interval in the question.

A bounded function on a cofinite domain is written as a bounded total function,
ignoring its arbitrarily assigned values at the finitely many missing points.
The completion is identified by its universal concrete description below.
-/

namespace OMA.S_mo_92320

open Set Topology
noncomputable section

variable {X Y Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]

/-- The irreducibility condition on the compact extremally disconnected cover. -/
def AbsoluteMap (h : C(Y, X)) : Prop :=
  Function.Surjective h ∧ ∀ s : Set Y, IsClosed s → h '' s = univ → s = univ

abbrev Punct (x : X) := ↥({x}ᶜ : Set X)

/-- The map β(X ∖ {x}) → X extending the inclusion. -/
def project [CompactSpace X] [T2Space X] (x : X) : C(StoneCech (Punct x), X) :=
  ⟨_, continuous_stoneCechExtend (continuous_subtype_val (p := fun z => z ∈ ({x}ᶜ : Set X)))⟩

/-- Coincidence with a representative away from its exceptional finite set. -/
def Represents (p : C(Q, X)) (s : Set X) (f : X → ℂ) (u : C(Q, ℂ)) : Prop :=
  ∀ z, p z ∉ s → u z = f (p z)

/-- The copy of the cofinite-domain algebra inside the algebra of continuous functions. -/
def CofiniteFunction (p : C(Q, X)) (u : C(Q, ℂ)) : Prop :=
  ∃ (s : Set X) (_ : s.Finite) (f : X → ℂ), ContinuousOn f sᶜ ∧ Represents p s f u

/-- Every cofinite representative extends uniquely, with exactly its sup norm,
and the resulting functions are dense. Uniqueness on the common cofinite domain
makes this an isometric star-algebra identification on equivalence classes.
The last clause identifies the maximal ideal space of the completion. -/
def RealizesCompletion [CompactSpace Q] [T2Space Q] (p : C(Q, X)) : Prop :=
  (∀ (s : Set X), s.Finite → ∀ f : X → ℂ, ContinuousOn f sᶜ →
    (∃ R : ℝ, ∀ x, ‖f x‖ ≤ R) → ∃! u : C(Q, ℂ), Represents p s f u) ∧
  (∀ (s : Set X), s.Finite → ∀ (f : X → ℂ) (u : C(Q, ℂ)), Represents p s f u →
    ∀ R : ℝ, 0 ≤ R → (‖u‖ ≤ R ↔ ∀ x ∉ s, ‖f x‖ ≤ R)) ∧
  Dense {u : C(Q, ℂ) | CofiniteFunction p u} ∧
  Nonempty (Q ≃ₜ WeakDual.characterSpace ℂ C(Q, ℂ))

/-- The quotient relation tests only the puncture at the common image. A continuous
surjection from compact Y onto Hausdorff Q realizes its quotient topology. -/
def ProposedQuotient [CompactSpace X] [T2Space X] (h : C(Y, X)) : Prop :=
  ∃ l : ∀ x : X, C(Y, StoneCech (Punct x)),
    (∀ x y, project x (l x y) = h y) ∧
    ∃ (Q : Type) (τ : TopologicalSpace Q) (_ : CompactSpace Q) (_ : T2Space Q)
      (q : C(Y, Q)) (p : C(Q, X)),
      Function.Surjective q ∧ (∀ y, p (q y) = h y) ∧
      (∀ y z, q y = q z ↔ h y = h z ∧ l (h y) y = l (h y) z) ∧
      RealizesCompletion p

theorem main : ∀ {X Y : Type} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ExtremallyDisconnected Y]
    (h : C(Y, X)) (hh : AbsoluteMap h),
    ProposedQuotient h ↔ ∀ x : X, Dense ({x}ᶜ : Set X) := by
  sorry

end
end OMA.S_mo_92320
