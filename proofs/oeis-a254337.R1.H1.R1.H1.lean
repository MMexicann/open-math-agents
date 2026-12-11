import OMAReductions.R_oeis_a254337_R1_H1_R1
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Defs

-- Step oeis-a254337.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a254337.R1.H1.R1
-- Credit: @MMexicann

-- For a prefix of sum s, the unused even number 2s + 6 gives total 3(s + 2).
private theorem even_extension (b : ℕ → ℕ) (n : ℕ) :
    ∃ m : ℕ, 4 ≤ m ∧ Even m ∧ (∀ j < n, b j ≠ m) ∧
      ¬ Nat.Prime ((∑ k ∈ Finset.range n, b k) + m) := by
  let s := ∑ k ∈ Finset.range n, b k
  refine ⟨2 * s + 6, by omega, ⟨s + 3, by omega⟩, ?_, ?_⟩
  · intro j hj
    have hle : b j ≤ s :=
      Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
    omega
  · change ¬ Nat.Prime (s + (2 * s + 6))
    intro hp
    have hd : 3 ∣ s + (2 * s + 6) := ⟨s + 2, by omega⟩
    have := (Nat.dvd_prime hp).mp hd
    omega

private noncomputable def evenSequence (n : ℕ) : ℕ := by
  classical
  exact if n < 2 then n else
    Nat.find (even_extension (fun j => if _h : j < n then evenSequence j else 0) n)
termination_by n

theorem OMA.solution : OMA.R_oeis_a254337_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a254337_R1_H1_R1.H1
  classical
  refine ⟨evenSequence, ?_, ?_, ?_⟩
  · rw [evenSequence, if_pos (by decide : 0 < 2)]
  · rw [evenSequence, if_pos (by decide : 1 < 2)]
  intro n hn
  let t := fun j => if _h : j < n then evenSequence j else 0
  have ht (j : ℕ) (hj : j < n) : t j = evenSequence j := dif_pos hj
  have hs : (∑ k ∈ Finset.range n, t k) = ∑ k ∈ Finset.range n, evenSequence k :=
    Finset.sum_congr rfl fun j hj => ht j (Finset.mem_range.mp hj)
  have heq : evenSequence n = Nat.find (even_extension t n) := by
    rw [evenSequence, if_neg (by omega : ¬ n < 2)]
  obtain ⟨h4, he, hf, hp⟩ := Nat.find_spec (even_extension t n)
  rw [heq, ← hs]
  refine ⟨h4, he, fun j hj => ?_, hp, ?_⟩
  · rw [← ht j hj]
    exact hf j hj
  · intro m hm hme hlt
    by_cases h : ∃ j < n, evenSequence j = m
    · exact Or.inl h
    right
    by_contra hnp
    refine Nat.find_min (even_extension t n) hlt ⟨hm, hme, ?_, hnp⟩
    intro j hj heq'
    exact h ⟨j, hj, (ht j hj).symm.trans heq'⟩
