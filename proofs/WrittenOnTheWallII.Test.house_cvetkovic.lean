import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Matrix Polynomial WrittenOnTheWallII.Test

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.house_cvetkovic := by
  classical
  let f : ℝ[X] := X^3 - 2*X^2 - 2*X + 2
  let A := HouseGraph.adjMatrix ℝ
  have hA : A = !![0,1,0,1,0; 1,0,1,0,0; 0,1,0,1,1; 1,0,1,0,1; 0,0,1,1,0] := by
    ext i j
    change (if HouseGraph.Adj i j then (1 : ℝ) else 0) = _
    fin_cases i <;> fin_cases j <;>
      norm_num [HouseGraph, fromEdgeSet_adj, Sym2.eq_iff, Fin.ext_iff]
  have hp : A.charpoly = X * (X+C 2) * f := by
    rw [hA]
    simp [f, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Matrix.charmatrix_apply, Fin.succAbove, C_ofNat]
    ring
  have ivt (l r : ℝ) (hl : l ≤ r) (h : 0 ∈ Set.uIcc (f.eval l) (f.eval r)) :
      ∃ x ∈ Set.Icc l r, f.eval x = 0 := by
    rw [← Set.uIcc_of_le hl]
    exact intermediate_value_uIcc f.continuous.continuousOn h
  obtain ⟨a, ⟨_, ha⟩, hfa⟩ := ivt (-3/2) (-1) (by norm_num) (by norm_num [f, Set.mem_uIcc])
  obtain ⟨b, ⟨hb, hb'⟩, hfb⟩ := ivt (1/2) 1 (by norm_num) (by norm_num [f, Set.mem_uIcc])
  obtain ⟨c, ⟨hc, _⟩, hfc⟩ := ivt 2 3 (by norm_num) (by norm_num [f, Set.mem_uIcc])
  have hd : f.natDegree = 3 := by dsimp [f]; compute_degree!
  have hn : f ≠ 0 := fun h => by simp [h] at hd
  have hr : f.roots = a ::ₘ b ::ₘ c ::ₘ 0 := by
    refine roots_eq_of_natDegree_le_card_of_ne_zero
      (S := ⟨a ::ₘ b ::ₘ c ::ₘ 0, ?_⟩) ?_ (by rw [Finset.card_mk, hd]; rfl) hn
    · simp [Multiset.nodup_cons] <;> grind
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl <;> assumption
  change Multiset.countP (0 = ·) _ + min (Multiset.countP (0 < ·) _) (Multiset.countP (0 > ·) _) = 3
  rw [hp, roots_mul (by simp [hn, X_add_C_ne_zero]), roots_mul (by simp [X_add_C_ne_zero]),
    roots_X, roots_X_add_C, hr]
  have h1 : a < 0 := by linarith
  have h2 : 0 < b := by linarith
  have h3 : 0 < c := by linarith
  simp only [Multiset.singleton_add, Multiset.cons_add, Multiset.countP_cons, Multiset.countP_zero]
  norm_num [h1, h1.ne', h1.not_gt, h2, h2.ne, h2.not_gt, h3, h3.ne, h3.not_gt]
