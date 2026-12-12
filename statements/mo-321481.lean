import Mathlib

/-!
# The Stone space of the free σ-algebra

Source: https://mathoverflow.net/questions/321481
Credit: @MMexicann

We give a concrete answer to the three open-ended questions for every
infinite generator set I, including ω₁. As in the question, we use the
Baire σ-algebra of the two-point cube, i.e. its product σ-algebra.

1. Realize the Stone space Y by closing the evaluations in a larger cube.
   Prove the Stone identification by showing preimage gives a bijection
   of its clopens onto precisely the given measurable sets.
2. Compare Y with X by the coordinate projection and its dense section.
   Every fibre has extra points and the section is nowhere continuous.
   Continuous real functions on Y correspond
   exactly to bounded Baire functions on X.
3. Give unique regular finite Borel representatives for integration against
   all finite measures on X. There is a genuine asymmetry: in each fibre
   all points other than the section together have measure zero, so e.g.
   their individual Dirac masses cannot represent such integrals.
-/

open Set Function MeasureTheory

namespace OMA.S_mo_321481

abbrev X (I : Type) := I → Bool

abbrev Event (I : Type) := {s : Set (X I) // MeasurableSet s}

variable {I : Type}

noncomputable def test (x : X I) (s : Event I) : Bool := by
  classical
  exact decide (x ∈ s.val)

abbrev Y (I : Type) := ↥(closure (range (test (I := I))))

noncomputable def e (x : X I) : Y I :=
  ⟨test x, subset_closure (mem_range_self _)⟩

def coord (i : I) : Event I :=
  ⟨{x | x i = true}, (measurable_pi_apply (X := fun _ : I => Bool) i) (measurableSet_singleton true)⟩

def project (y : Y I) (i : I) : Bool := y.val (coord i)

-- Use the full Borel σ-algebra on the Stone space.
local instance (priority := high) stoneBorel (I : Type) : MeasurableSpace (Y I) :=
  borel (Y I)

def represents (μ : Measure (X I)) (ν : Measure (Y I)) : Prop :=
  IsFiniteMeasure ν ∧ ν.Regular ∧
    ∀ f : C(Y I, ℝ), ∫ y, f y ∂ν = ∫ x, f (e x) ∂μ

theorem main : ∀ (I : Type) [Infinite I],
    CompactSpace (Y I) ∧ T2Space (Y I) ∧ TotallyDisconnectedSpace (Y I) ∧
    (∀ s : Set (X I), MeasurableSet s ↔
      ∃! t : Set (Y I), IsClopen t ∧ e ⁻¹' t = s) ∧
    DenseRange (e (I := I)) ∧ Continuous (project (I := I)) ∧
    LeftInverse (project (I := I)) e ∧
    (∀ x : X I, ∃ y : Y I, project y = x ∧ y ≠ e x) ∧
    (∀ x : X I, ¬ ContinuousAt e x) ∧
    (∀ g : X I → ℝ, (Measurable g ∧ ∃ c : ℝ, ∀ x, ‖g x‖ ≤ c) ↔
      ∃! f : C(Y I, ℝ), ∀ x, f (e x) = g x) ∧
    (∀ μ : Measure (X I), IsFiniteMeasure μ → ∃! ν : Measure (Y I), represents μ ν) ∧
    (∀ (μ : Measure (X I)) (ν : Measure (Y I)), IsFiniteMeasure μ →
      represents μ ν → ∀ x : X I, ν {y | project y = x ∧ y ≠ e x} = 0) := by
  sorry

end OMA.S_mo_321481
