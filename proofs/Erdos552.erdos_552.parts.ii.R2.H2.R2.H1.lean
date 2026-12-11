import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card

-- Credit: @MMexicann

open Finset

-- Each ordered pair of distinct high points is counted by at most one block.
lemma block_energy {V : Type} [DecidableEq V] (B : V → Finset V) (L H : Finset V)
    (hcodeg : ∀ x y, x ≠ y → ∀ u ∈ B x, u ∈ B y → ∀ v ∈ B x, v ∈ B y → u = v) :
    let T := ∑ x ∈ L, (H.filter fun u => u ∈ B x).card
    T ^ 2 ≤ L.card * (T + H.card * (H.card - 1)) := by
  let C := fun x => H.filter fun u => u ∈ B x
  let P := fun x => (C x).offDiag
  have hdis : (L : Set V).PairwiseDisjoint P := by
    intro x _ y _ hxy
    refine disjoint_left.mpr ?_
    intro p hx hy
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp hx
    obtain ⟨hu', hv', _⟩ := mem_offDiag.mp hy
    exact hne (hcodeg x y hxy p.1 (mem_filter.mp hu).2 (mem_filter.mp hu').2
      p.2 (mem_filter.mp hv).2 (mem_filter.mp hv').2)
  have hsub : L.biUnion P ⊆ H.offDiag := by
    intro p hp
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hp
    exact offDiag_mono (filter_subset _ H) hx
  have hp : (∑ x ∈ L, (P x).card) ≤ H.card * (H.card - 1) := by
    rw [← card_biUnion hdis, Nat.mul_sub, Nat.mul_one, ← offDiag_card]
    exact card_le_card hsub
  let r := fun x => (C x).card
  have hs : ∀ x, r x ^ 2 = r x + (P x).card := by
    intro x
    dsimp [r, P]
    rw [offDiag_card, pow_two]
    have he : (C x).card ≤ (C x).card * (C x).card := by
      by_cases h : (C x).card = 0
      · simp [h]
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    exact (Nat.add_sub_of_le he).symm
  calc
    (∑ x ∈ L, r x)^2 ≤ L.card * ∑ x ∈ L, r x ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq L (fun _ => (1 : ℕ)) r
    _ = L.card * ((∑ x ∈ L, r x) + ∑ x ∈ L, (P x).card) := by
      simp_rw [hs, sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)

lemma block_estimate {s l T d : ℕ} (ht : s * (d+1) ≤ T)
    (hc : T^2 ≤ l * (T + s*(s-1))) : s * (d+1)^2 ≤ l * (d+s) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht0 : 0 < T := lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero hs)
    (Nat.succ_pos d)) ht
  have h : T * (T * (d+1)) ≤ T * (l * (d+s)) := by
    calc
      T * (T * (d+1)) = T^2 * (d+1) := by rw [pow_two, Nat.mul_assoc]
      _ ≤ l * (T + s*(s-1)) * (d+1) := Nat.mul_le_mul_right _ hc
      _ = l * (T*(d+1) + s*(d+1)*(s-1)) := by
        rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_right_comm s]
      _ ≤ l * (T*(d+1) + T*(s-1)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)
      _ = T * (l * (d+s)) := by
        rw [← Nat.mul_add, show d+1+(s-1) = d+s by omega, Nat.mul_left_comm]
  rw [pow_two, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ ht).trans (Nat.le_of_mul_le_mul_left h ht0)

-- The high points in an edge-minimal example form an independent set.
theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R2.H1 := by
  intro V _ _ B d hsym hcodeg hind
  let H := univ.filter fun x => d < (B x).card
  let L := univ \ H
  have hl : L.card = Fintype.card V - H.card := by
    rw [show L = univ \ H from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
  have ht : H.card * (d+1) ≤ ∑ x ∈ L, (H.filter fun u => u ∈ B x).card := by
    have hu : ∀ x, (H.filter fun u => u ∈ B x).card =
        ∑ u ∈ H, if u ∈ B x then 1 else 0 := fun _ => card_filter _ _
    simp_rw [hu]
    rw [sum_comm]
    calc
      H.card * (d+1) = ∑ _ ∈ H, (d+1) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have hhigh := (mem_filter.mp hu).2
        have hsub : B u ⊆ L.filter fun x => u ∈ B x := by
          intro x hx
          exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hh =>
            hind u x hhigh (mem_filter.mp hh).2 hx⟩, hsym u x hx⟩
        have hh := Nat.le_trans hhigh (card_le_card hsub)
        rw [card_filter] at hh
        exact hh
  have he := block_energy B L H hcodeg
  dsimp only at he
  rw [hl] at he
  exact block_estimate ht he
