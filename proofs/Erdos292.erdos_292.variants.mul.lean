import FormalConjectures.ErdosProblems.«292»

-- Credit: @science-prince (incumbent proof)

open Finset

theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.mul := by
  rintro m ⟨S, hS, hm, h⟩ n ⟨T, hT, hn, k⟩
  simp only [subset_iff, mem_Icc] at hS hT
  have mp := (hS hm).1
  have B {b} (hb : b ∈ T) : m ≤ m * b ∧ m * b ≤ m * n :=
    ⟨Nat.le_mul_of_pos_right _ (hT hb).1, Nat.mul_le_mul_left _ (hT hb).2⟩
  have := B hn
  refine ⟨S.erase m ∪ T.image (m * ·),
    by grind only [subset_iff, mem_Icc, mem_union, mem_erase, mem_image],
    mem_union_right _ (mem_image_of_mem _ hn), ?_⟩
  rw [sum_union (by grind only [disjoint_left, mem_erase, mem_image]), sum_erase_eq_sub hm,
    sum_image fun _ _ _ _ => mul_left_cancel₀ (by omega)]
  simp_all [one_div, ← sum_mul]
