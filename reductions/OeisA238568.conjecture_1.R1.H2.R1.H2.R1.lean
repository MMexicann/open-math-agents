import OMAReductions.R_OeisA238568_conjecture_1_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting

-- Credit: @MMexicann
-- Count occupied prime gaps once, then charge repetitions to empty blocks.
-- The sieve on occupied gaps needs only trial division through 13 on the cofactor.

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R1_H2_R1

open Finset

/-- Count gaps meeting the grid n, 2n, ... whose indices pass the sieve. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, 60 < n →
    ((Icc (Nat.primeCounting n) (Nat.primeCounting ((n - 1) * n))).filter fun u =>
      (Nat.nth Nat.Prime (u - 1) - 1) / n < (Nat.nth Nat.Prime u - 1) / n ∧
      ∃ p : ℕ, n - n / 5 < p ∧ p.Prime ∧ p * p ≤ n ^ 2 - u ∧
        p ∣ n ^ 2 - u ∧ 13 < ((n ^ 2 - u) / p).minFac).card ≤
    n / (5 * n.log2) - n / (5 * n.log2) / 10

/-- An aggregate bound on empty blocks, allowing exceptions to a pointwise gap bound. -/
def H2 : Prop :=
  ∀ n : ℕ, 60 < n →
    ((Ico 1 n).filter fun k =>
      k + 1 < n ∧ Nat.primeCounting (k * n) = Nat.primeCounting ((k + 1) * n)).card ≤
    n / (5 * n.log2) / 10

lemma gap_meets_grid {k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (Nat.nth Nat.Prime (Nat.primeCounting (k * n) - 1) - 1) / n <
      (Nat.nth Nat.Prime (Nat.primeCounting (k * n)) - 1) / n := by
  let u := Nat.primeCounting (k * n)
  have hn' : 0 < n := by omega
  have hx : 2 ≤ k * n := hn.trans (Nat.le_mul_of_pos_left n hk)
  have hu : 1 ≤ u :=
    le_trans (by decide : 1 ≤ Nat.primeCounting 2) (Nat.monotone_primeCounting hx)
  have hlo : Nat.nth Nat.Prime (u - 1) < k * n + 1 :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp (show u - 1 < u by omega)
  have hhi : k * n + 1 ≤ Nat.nth Nat.Prime u :=
    (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (le_refl u)
  change (Nat.nth Nat.Prime (u - 1) - 1) / n < (Nat.nth Nat.Prime u - 1) / n
  apply lt_of_lt_of_le (b := k)
  · apply (Nat.div_lt_iff_lt_mul hn').mpr
    omega
  · apply (Nat.le_div_iff_mul_le hn').mpr
    omega

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1_H2_R1.H2 := by
  classical
  intro hSieve hEmpty n hn
  let f := fun k : ℕ => Nat.primeCounting (k * n)
  let S := (Ico 1 n).filter fun k =>
    ∃ p q : ℕ, n - n / 5 < p ∧ p ≤ q ∧ p.Prime ∧ q.Prime ∧ n ^ 2 - f k = p * q
  let E := fun k : ℕ => k + 1 < n ∧ f k = f (k + 1)
  let B := n / (5 * n.log2)
  change S.card ≤ B
  have he : (S.filter E).card ≤ B / 10 := by
    refine le_trans (card_le_card ?_) (hEmpty n hn)
    intro k hk
    obtain ⟨hks, he⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨(mem_filter.mp hks).1, he⟩
  have hm : Monotone f :=
    fun _ _ h => Nat.monotone_primeCounting (Nat.mul_le_mul_right n h)
  have hlast : ∀ k ∈ S.filter (fun k => ¬ E k), ∀ j ∈ S, f k = f j → j ≤ k := by
    intro k hk j hj heq
    by_contra! hkj
    have hjn := (mem_Ico.mp (mem_filter.mp hj).1).2
    exact (mem_filter.mp hk).2 ⟨by omega, le_antisymm (hm (Nat.le_succ k))
      ((hm hkj).trans_eq heq.symm)⟩
  have hs : (S.filter fun k => ¬ E k).card ≤ B - B / 10 := by
    refine le_trans (card_le_card_of_injOn f ?_ ?_) (hSieve n hn)
    · intro k hk
      obtain ⟨hkn, p, q, hp, hpq, hpp, hqq, heq⟩ :=
        mem_filter.mp (show k ∈ S from (mem_filter.mp hk).1)
      obtain ⟨hk1, hkn'⟩ := mem_Ico.mp hkn
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, hm (show k ≤ n - 1 by omega)⟩,
        gap_meets_grid (by omega) hk1, p, hp, hpp, ?_, ?_, ?_⟩
      · simpa [f] using hm hk1
      · rw [heq]
        exact Nat.mul_le_mul_left p hpq
      · rw [heq]
        exact dvd_mul_right p q
      · rw [heq, Nat.mul_div_cancel_left _ hpp.pos, hqq.minFac_eq]
        omega
    · intro i hi j hj hij
      exact le_antisymm (hlast j hj i (mem_filter.mp hi).1 hij.symm)
        (hlast i hi j (mem_filter.mp hj).1 hij)
  rw [← card_filter_add_card_filter_not E]
  omega

end OMA.R_OeisA238568_conjecture_1_R1_H2_R1_H2_R1
