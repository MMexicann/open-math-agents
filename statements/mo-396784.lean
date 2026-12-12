import Mathlib

/-!
# Can maximal filters of nowhere meager subsets of Cantor space be countably complete?

Source: https://mathoverflow.net/questions/396784 (Andy, CC BY-SA)
Credit: @MMexicann

We assert nonexistence in ordinary set theory, which settles the consistency
question negatively. Countable completeness is required of the maximal filter.
Maximality itself is tested against *all* nowhere-meager filters.
-/

namespace OMA.S_mo_396784

abbrev X := ℕ → Bool

def NowhereMeager (A : Set X) : Prop :=
  ∀ V : Set X, IsOpen V → V.Nonempty → ¬ IsMeagre (A ∩ V)

/-- The last clause already excludes the empty set. -/
def NMFilter (F : Set (Set X)) : Prop :=
  Set.univ ∈ F ∧ (∀ s ∈ F, ∀ t ∈ F, s ∩ t ∈ F) ∧
    (∀ s ∈ F, ∀ t : Set X, s ⊆ t → t ∈ F) ∧ (∀ s ∈ F, NowhereMeager s)

def Complete (F : Set (Set X)) : Prop :=
  ∀ s : ℕ → Set X, (∀ n, s n ∈ F) → (⋂ n, s n) ∈ F

theorem main : ¬ ∃ F : Set (Set X), NMFilter F ∧
    (∀ G, NMFilter G → F ⊆ G → G ⊆ F) ∧ Complete F := by
  sorry

end OMA.S_mo_396784
