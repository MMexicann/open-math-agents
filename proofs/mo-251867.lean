import OMAStatements.S_mo_251867

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251867.main) :=
  fun h ↦ ((h 1 0 ⊥ ⊥ 0 0 ⟨@.relIsoOfIsEmpty _ _ _ _ ⟨(·.2.elim0)⟩ _⟩).1.some 0).elim0
