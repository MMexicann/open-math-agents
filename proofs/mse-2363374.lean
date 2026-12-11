import OMAStatements.S_mse_2363374

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-2363374.lean#L4-L16 (via LTS Wiki)
open OMA.S_mse_2363374 Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2363374.main) := by
  intro h
  have K : ((seq 7).eval₂ C ![(X : ℤ[X]), X ^ 9]).support ⊆ (seq 7).support.image fun d => d 0 + 9 * d 1 := fun k hk => by
    rw [MvPolynomial.eval₂_eq', mem_support_iff, finsetSum_coeff] at hk
    obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    simp [Fin.prod_univ_two, ← pow_mul, ← pow_add] at hne
    exact Finset.mem_image.2 ⟨d, hd, hne.1.symm⟩
  have L := Finset.card_le_card (s := {2, 4, 6, 8, 9, 11, 13, 15, 18, 20, 22, 27, 29, 36}) (K.trans' (by
    simp [seq]
    ring_nf
    simp [Finset.insert_subset_iff, coeff_X_pow]))
  have := (L.trans Finset.card_image_le).trans_eq (h 7 (by decide))
  simp [Nat.fib_add_two] at this
