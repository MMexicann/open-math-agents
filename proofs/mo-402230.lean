import OMAStatements.S_mo_402230

-- Shorter proof by @MMexicann.
open OMA.S_mo_402230 Finset Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-402230.lean#L5-L8 (via LTS Wiki)
private theorem factorize {n a b c d : ℕ} :
    form a b c d = n ↔ (c + (a+b)) * (d + (a+b)) = shifted n a b := by
  unfold form shifted
  constructor <;> intro h <;> nlinarith only [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-402230.lean#L10-L52 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_402230.main := by
  intro n hn
  constructor
  · intro a b c d ha hb hc hd h
    unfold form at h
    constructor <;> nlinarith
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  have D {c d} (hc : 0 < c) (h : form a b c d = n) :
      shifted n a b / (c + (a+b)) = d + (a+b) := by
    rw [← factorize.mp h, Nat.mul_div_cancel_left _ (by omega)]
  refine Nat.card_congr {
    toFun := fun p => ⟨p.val.1 + (a+b), ?_⟩
    invFun := fun e => ⟨(e.val - (a+b), shifted n a b / e.val - (a+b)), ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · obtain ⟨⟨c,d⟩,hc,hd,h⟩ := p
    refine mem_filter.2 ⟨Nat.mem_divisors.2 ⟨⟨d + (a+b), (factorize.mp h).symm⟩,
      by unfold shifted; omega⟩, ?_⟩
    simp [D hc h, hc, hd]
  · obtain ⟨hm,hl,hr⟩ := mem_filter.1 e.property
    refine ⟨Nat.sub_pos_of_lt hl, Nat.sub_pos_of_lt hr, factorize.mpr ?_⟩
    dsimp
    rw [Nat.sub_add_cancel hl.le, Nat.sub_add_cancel hr.le,
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hm)]
  · rintro ⟨⟨c,d⟩,hc,hd,h⟩
    apply Subtype.ext
    simp [D hc h]
  · intro e
    exact Subtype.ext (Nat.sub_add_cancel (mem_filter.1 e.property).2.1.le)
