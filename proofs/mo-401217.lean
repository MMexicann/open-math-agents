import OMAStatements.S_mo_401217

-- Shortens the disproof by @koolkao in #25390.
-- An isolated fourth vertex never receives an increment. A half-integer
-- difference keeps the three other vertices from all having zero scores.

open OMA.S_mo_401217 Matrix Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401217.main) := by
  intro h
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, -1, 0; -1, 0, 1, 0; 1, -1, 0, 0; 0, 0, 0, 0]
  let Y : ℕ → Fin 4 → ℝ := Nat.rec ![1 / 2, 0, 0, 0] (fun _ v => v + θ (A.mulVec v))
  have hθ (v : Fin 4 → ℝ) (i : Fin 4) : ∃ z : ℤ, θ v i = z := by
    unfold θ
    split
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hy (k : ℕ) : (∃ z : ℤ, Y k 0 - Y k 1 = (z : ℝ) + 1 / 2) ∧ Y k 3 = 0 := by
    induction k with
    | zero => exact ⟨⟨0, by norm_num [Y]⟩, rfl⟩
    | succ k ih =>
      obtain ⟨⟨z, hz⟩, h3⟩ := ih
      obtain ⟨a, ha⟩ := hθ (A.mulVec (Y k)) 0
      obtain ⟨b, hb⟩ := hθ (A.mulVec (Y k)) 1
      constructor
      · refine ⟨z + a - b, ?_⟩
        change Y k 0 + θ (A.mulVec (Y k)) 0 - (Y k 1 + θ (A.mulVec (Y k)) 1) = _
        rw [ha, hb]
        push_cast
        linarith
      · change Y k 3 + θ (A.mulVec (Y k)) 3 = 0
        rw [h3, zero_add]
        unfold θ
        split
        · rename_i hm
          have e0 := hm 0
          have e1 := hm 1
          have e2 := hm 2
          norm_num [A, mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2
          have hi : 2 * z = -1 := by
            exact_mod_cast (show (2 : ℝ) * (z : ℝ) = -1 by linarith)
          omega
        · rfl
  have hs : A.transpose = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hr : A.mulVec (fun _ => 1) = 0 := by
    funext i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_four]
  have ht := tendsto_pi_nhds.mp (h 4 (by decide) A hs hr Y (fun _ => rfl)) (3 : Fin 4)
  simp only [Pi.smul_apply, (hy _).2, smul_eq_mul, mul_zero, mul_one] at ht
  have he := tendsto_nhds_unique ht tendsto_const_nhds
  norm_num [norm2, Fin.sum_univ_four] at he
