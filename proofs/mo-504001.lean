import OMAStatements.S_mo_504001

-- Credit: @MMexicann
-- Two progressions give quadratically many odd cross differences but only linearly many even differences.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/mo-504001.lean#L10-L61 (via LTS Wiki)
open Finset
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504001.main) := by
  intro h
  obtain ⟨c, f, N, h⟩ := h 2
  obtain ⟨d, q⟩ := exists_nat_gt (max (N : ℝ) (4 / c))
  obtain ⟨e, q⟩ := max_lt_iff.mp q
  norm_cast at e
  have z : 0 < d := by omega
  let S := ((range d).image fun i : ℕ => 2 * (i : ℤ)) ∪
    ((range d).image fun j : ℕ => -2 * ((d : ℤ) * j) - 1)
  obtain ⟨A, w, o, y⟩ := h S (e.le.trans (by
    apply le_trans _ (card_le_card subset_union_left)
    rw [card_image_of_injective, card_range]
    intro i j h
    dsimp at h
    omega))
  have D : d * d ≤ (S - S).card := by
    rw [← card_range (d * d)]
    refine card_le_card_of_injOn (fun i => 2 * (i : ℤ) + 1) ?_ (by intro i _ j _ h; dsimp at h; omega)
    intro t ht
    simp only [mem_coe, S, mem_sub, mem_union, mem_image, mem_range]
    refine ⟨_, .inl ⟨t % d, Nat.mod_lt _ z, rfl⟩, _, .inr
      ⟨t / d, (Nat.div_lt_iff_lt_mul z).2 (mem_range.mp ht), rfl⟩, ?_⟩
    have := Int.mul_ediv_add_emod (t : ℤ) d
    push_cast
    omega
  let I := Ico (-(d : ℤ)) d
  have s : A ⊆ I.image (2 * ·) ∪ I.image (2 * (d : ℤ) * ·) := by
    intro x u
    have := o x u 2 Nat.prime_two le_rfl
    obtain ⟨a, g, b, j, rfl⟩ := mem_sub.mp (w u)
    simp only [S, mem_union, mem_image, mem_range] at g j
    simp only [I, mem_union, mem_image, mem_Ico]
    rcases g with ⟨a, i, rfl⟩ | ⟨a, i, rfl⟩ <;>
      rcases j with ⟨b, j, rfl⟩ | ⟨b, j, rfl⟩ <;> try omega
    · exact .inl ⟨a - (b : ℤ), by omega, by ring⟩
    · exact .inr ⟨b - (a : ℤ), by omega, by ring⟩
  have b := (card_le_card s).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  simp [I] at b
  have a : (A.card : ℝ) ≤ 4 * d := by exact_mod_cast (show A.card ≤ 4 * d by omega)
  have W : (d : ℝ) * d ≤ (S - S).card := by exact_mod_cast D
  nlinarith [mul_le_mul_of_nonneg_left W f.le, mul_lt_mul_of_pos_right
    ((div_lt_iff₀ f).mp q) (Nat.cast_pos.mpr z)]
