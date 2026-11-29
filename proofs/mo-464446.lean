import OMAStatements.S_mo_464446

open OMA.S_mo_464446

theorem OMA.disproof : ¬ type_of% @OMA.S_mo_464446.main := by
  intro h
  obtain ⟨_, left⟩ := h 2 2 Neg.neg (by
    intro a _ b _ e
    exact neg_inj.mp e)
  have e : message Neg.neg ![fun _ : Fin 2 => 1 / 4, fun _ => -1 / 4] = message Neg.neg 0 := by
    funext i k
    fin_cases i <;> norm_num [message, Finset.sum_erase_eq_sub, Fin.sum_univ_two]
  simpa using congrFun (congrFun (left.injective e) 0) 0
