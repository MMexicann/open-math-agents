import OMAStatements.S_mo_137501

open MulAction

-- Original proof by @Aryan-Poonacha.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-137501.lean#L5-L30 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_137501.main := by
  intro n hn G _ _
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  let x : Fin n := ⟨0, by omega⟩
  have hm := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have :=
    Subgroup.NormalizerCondition.normal_of_coatom _ Group.normalizerCondition_of_isNilpotent hm
  have he : stabilizer G x = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => Subtype.ext (Equiv.ext fun y => ?_)
    obtain ⟨s, rfl⟩ := exists_smul_eq G x y
    change g ∈ stabilizer G (s • x)
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact (Subgroup.Normal.map_conj_eq (stabilizer G x) s).symm ▸ hg
  have hc := index_stabilizer_of_transitive G x
  rw [he, Subgroup.index_bot, Nat.card_fin] at hc
  rw [he] at hm
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (hc.symm ▸ hn)
  have : IsSimpleGroup G := ⟨fun K _ => or_iff_not_imp_left.mpr fun h =>
    hm.2 K (bot_lt_iff_ne_bot.mpr h)⟩
  exact ⟨hc ▸ IsSimpleGroup.prime_card (α := G), hc, inferInstance⟩
