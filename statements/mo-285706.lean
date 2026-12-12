import Mathlib

/-!
# Concavification of an Orlicz function

Source: https://mathoverflow.net/questions/285706 (Seven9)
Credit: @MMexicann

We use the definition of an Orlicz function in the author's comments and
the usual range 1 ≤ p < 2 for the stated basis criterion. The two basis
inequalities are tested uniformly on finite families of finitely supported
real coefficient vectors. All their supports fit in a common finite initial
segment, so the two natural dimensions below suffice. We use the Luxemburg
norm, and equivalence means two-sided comparison up to positive constants.

The interval in the question is the entire nonnegative half-line. Requiring
equivalence only near zero is a different condition for sequence spaces.
-/

namespace OMA.S_mo_285706

open Filter

def Orlicz (M : ℝ → ℝ) : Prop :=
  Function.Even M ∧ ConvexOn ℝ Set.univ M ∧ M 0 = 0 ∧
  (∀ t, 0 ≤ M t) ∧ Tendsto M atTop atTop

noncomputable def lux (M : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∑ i, M (|x i| / r) ≤ 1}

def BasisConvex (M : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
    lux M (fun j => (∑ i, |x i j| ^ p) ^ (1 / p)) ≤
      K * (∑ i, lux M (x i) ^ p) ^ (1 / p)

def BasisConcaveTwo (M : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (x : Fin n → Fin d → ℝ),
    Real.sqrt (∑ i, lux M (x i) ^ 2) ≤
      K * lux M (fun j => Real.sqrt (∑ i, |x i j| ^ 2))

def Comparable (f g : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, 0 ≤ t → c * f t ≤ g t ∧ g t ≤ C * f t

theorem main : ∀ (M : ℝ → ℝ) (p : ℝ), Orlicz M → 1 ≤ p → p < 2 →
    (BasisConvex M p ∧ BasisConcaveTwo M ↔
      (∃ g : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) g ∧
        Comparable (fun t => M (|t| ^ (1 / p))) g) ∧
      (∃ g : ℝ → ℝ, ConcaveOn ℝ (Set.Ici 0) g ∧
        Comparable (fun t => M (Real.sqrt t)) g)) := by
  sorry

end OMA.S_mo_285706
