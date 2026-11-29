import OMAStatements.S_mo_151738

open Matrix

private abbrev Idx := Σ _ : Fin 2, Fin 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_151738.main) := by
  intro h
  let M : Matrix Idx Idx ℂ := fun x y =>
    if y.1 < x.1 then 0 else if x.1 = 1 then -1 else if y.1 = 0 then 1 else 2
  let P : Matrix Idx Idx ℂ := fun x y =>
    if y.1 < x.1 then 0 else if x.1 = 1 then -1 else 1
  let d : Idx → ℂ := fun x => if x.1 = 0 then 1 else -1
  obtain ⟨PP, MP⟩ : P * P = 1 ∧ M * P = P * diagonal d := by
    constructor <;> ext ⟨i,a⟩ ⟨j,b⟩
    all_goals
      obtain rfl : a = b := Subsingleton.elim a b
      first
      | rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
      | rw [Matrix.mul_apply, Fintype.sum_sigma]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, M, P, d, diagonal_apply, one_apply] <;>
        (try norm_num) <;> exact Subsingleton.elim _ _
  have u : IsUnit P := IsUnit.of_mul_eq_one P PP
  have key := h 2 (fun _ => 1) M (fun x y hxy => by simp [M,hxy])
    (fun i => ⟨2, by decide, by
      ext a b
      obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos rfl]
      change M ⟨i,0⟩ ⟨i,0⟩ * M ⟨i,0⟩ ⟨i,0⟩ = 1
      fin_cases i <;> norm_num [M]⟩)
    ⟨P, d, u, by
      rw [mul_assoc,MP,←mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),one_mul]⟩
    ⟨0,0⟩ ⟨1,0⟩ (by simp)
  simp [M] at key
