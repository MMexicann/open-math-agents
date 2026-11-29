import OMAStatements.S_oeis_a235882

/-! The row-transfer counting framework is from @jleguina, PR #29537. -/

namespace OMA.S_oeis_a235882

open PowerSeries Finset



/-! ## The window condition, rows and the transfer -/

/-- A row. -/
abbrev Row := Fin 7 → Fin 3

/-- The window condition on the 2 X 2 block with top row (p, q) and bottom row (r, s). -/
def P (p q r s : Fin 3) : Prop :=
  medEq (p).val (q).val (r).val (s).val = true

instance (p q r s : Fin 3) : Decidable (P p q r s) := by unfold P; infer_instance

/-- Row s may follow row r: every block between them satisfies P. -/
def rowOK (r s : Fin 7 → Fin 3) : Prop :=
  ∀ j j' : Fin 7, j'.val = j.val + 1 → P (r j) (r j') (s j) (s j')

instance : DecidableRel rowOK := fun r s => by unfold rowOK; infer_instance

/-- Consecutive rows allowed. -/
def Valid {m : ℕ} (x : Fin m → Fin 7 → Fin 3) : Prop :=
  ∀ i i' : Fin m, i'.val = i.val + 1 → rowOK (x i) (x i')

instance {m : ℕ} : DecidablePred (@Valid m) := fun x => by unfold Valid; infer_instance

/-- The number of valid arrays with n + 1 rows. -/
def cnt (n : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 7 → Fin 3)).filter Valid).card

lemma a_eq (n : ℕ) : a n = cnt n := by
  unfold a cnt
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

/-- W(n, r): valid arrays with n + 1 rows whose first row is r. -/
def W (n : ℕ) (r : Fin 7 → Fin 3) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 7 → Fin 3)).filter (fun x => Valid x ∧ x 0 = r)).card

lemma valid_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    Valid (Fin.cons r g : Fin (n + 2) → Row) ↔ rowOK r (g 0) ∧ Valid g := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, hg⟩ i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have hj : j = 0 := by ext; simp at hij; omega
        subst hj
        simpa using h0
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact hg i j (by simp at hij; omega)

lemma cnt_sum (n : ℕ) : cnt n = ∑ r : Row, W n r := by
  unfold cnt W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  congr 1
  ext f
  simp

lemma W_zero (r : Row) : W 0 r = 1 := by
  unfold W
  rw [Finset.card_eq_one]
  refine ⟨fun _ => r, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hf⟩
    funext i
    rw [Fin.fin_one_eq_zero i, hf]
  · rintro rfl
    refine ⟨?_, rfl⟩
    intro i j hij
    have := j.isLt
    omega

/-- Prepending the row r. -/
def consEmb (n : ℕ) (r : Row) : (Fin (n + 1) → Row) ↪ (Fin (n + 2) → Row) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Row) (g : Fin (n + 1) → Row) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r : Row) :
    W (n + 1) r = ∑ s : Row, if rowOK r s then W n s else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Row)).filter (fun f => Valid f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Row)).filter (fun g => rowOK r (g 0) ∧ Valid g)).map
        (consEmb n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0⟩
      refine ⟨Fin.tail f, (valid_cons _ _).mp ?_, ?_⟩
      · rwa [← h0, Fin.cons_self_tail]
      · rw [← h0, Fin.cons_self_tail]
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(valid_cons r g).2 hg, by simp⟩
  unfold W
  rw [e, Finset.card_map]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with hr <;> first | rw [card_eq_zero] | congr 1
  all_goals
    ext g
    by_cases hg : g 0 = s <;> simp [hg, hr]

/-! Encode the three colors in `ZMod 2 × ZMod 2`. Successor rows differ by a
fixed translation, with exactly one forbidden offset per used color. -/

private abbrev Colors := ZMod 2 × ZMod 2

private def pack (c : Fin 3) : Colors := (if c = 1 then 1 else 0, if c = 2 then 1 else 0)

private def missing : Colors := (1, 1)

private def unpack (v : Colors) : Fin 3 := if v.1 = 1 then 1 else if v.2 = 1 then 2 else 0

private theorem pack_inj : Function.Injective pack := by decide

private theorem pack_ne_missing : ∀ c, pack c ≠ missing := by decide

private theorem pack_unpack : ∀ v, v ≠ missing → pack (unpack v) = v := by decide

private theorem block_iff : ∀ p q r s,
    P p q r s ↔ pack r - pack p = pack s - pack q := by decide

private theorem row_constant (r s : Row) : rowOK r s ↔
    ∀ j, pack (s j) - pack (r j) = pack (s 0) - pack (r 0) := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => rfl
    | succ i ih => exact ((block_iff _ _ _ _).1 (h i.castSucc i.succ rfl)).symm.trans ih
  · intro h j j' _
    exact (block_iff _ _ _ _).2 ((h j).trans (h j').symm)

private def used (r : Row) : Finset Colors := univ.image fun j : Fin 7 => pack (r j)

private def offsets (r : Row) : Finset Colors := univ \ (used r).image (missing - ·)

private theorem mem_offsets {r : Row} {v : Colors} :
    v ∈ offsets r ↔ ∀ j, v + pack (r j) ≠ missing := by
  simp only [offsets, used, image_image, Function.comp_apply, mem_sdiff, mem_image, mem_univ,
    true_and, not_exists, sub_eq_iff_eq_add]
  simp only [ne_comm]

private def shift (r : Row) (v : Colors) : Row := fun j => unpack (v + pack (r j))

private theorem pack_shift {r : Row} {v : Colors} (hv : v ∈ offsets r) (j : Fin 7) :
    pack (shift r v j) = v + pack (r j) := pack_unpack _ (mem_offsets.1 hv j)

private def successors (r : Row) : Finset Row := univ.filter (rowOK r)

private theorem successors_image (r : Row) : successors r = (offsets r).image (shift r) := by
  ext s
  simp only [successors, mem_filter, mem_univ, true_and, mem_image, row_constant]
  constructor
  · intro h
    let v := pack (s 0) - pack (r 0)
    have he (j : Fin 7) : pack (s j) = v + pack (r j) := sub_eq_iff_eq_add.mp (h j)
    have hv : v ∈ offsets r := mem_offsets.2 fun j => by rw [← he j]; exact pack_ne_missing _
    exact ⟨v, hv, funext fun j => pack_inj ((pack_shift hv j).trans (he j).symm)⟩
  · rintro ⟨v, hv, rfl⟩ j
    simp [pack_shift hv]

private def weight (r : Row) : ℕ := 4 - (used r).card

private theorem successors_card (r : Row) : (successors r).card = weight r := by
  rw [successors_image, card_image_of_injOn]
  · simp [offsets, weight, card_sdiff_of_subset (subset_univ _),
      card_image_of_injective _ sub_right_injective, Fintype.card_prod, ZMod.card]
  · intro v hv w hw he
    exact add_right_cancel ((pack_shift hv 0).symm.trans
      ((congrArg (fun s : Row => pack (s 0)) he).trans (pack_shift hw 0)))

private theorem used_card_eq {r s : Row} (h : rowOK r s) : (used s).card = (used r).card := by
  let v := pack (s 0) - pack (r 0)
  have he : used s = (used r).image (v + ·) := by
    simp only [used, image_image]
    congr 1
    funext j
    exact sub_eq_iff_eq_add.mp ((row_constant r s).1 h j)
  rw [he, card_image_of_injective _ (add_right_injective _)]

private theorem W_pow (n : ℕ) (r : Row) : W n r = weight r ^ n := by
  induction n generalizing r with
  | zero => simp [W_zero]
  | succ n ih =>
    rw [W_succ, ← sum_filter]
    calc
      _ = ∑ s ∈ successors r, weight r ^ n := by
        apply sum_congr rfl
        intro s hs
        have h := used_card_eq (mem_filter.1 hs).2
        simpa only [weight, h] using ih s
      _ = _ := by rw [sum_const, smul_eq_mul, successors_card, pow_succ, Nat.mul_comm]

private def colors (r : Row) : Finset (Fin 3) := univ.image r

private theorem used_card_colors (r : Row) : (used r).card = (colors r).card := by
  change (univ.image (pack ∘ r)).card = (colors r).card
  rw [← image_image, card_image_of_injective _ pack_inj]
  rfl

private def paletteCount (s : Finset (Fin 3)) : ℕ :=
  ((univ : Finset Row).filter (fun r => colors r = s)).card

private theorem palette_sum (s : Finset (Fin 3)) :
    ∑ t ∈ s.powerset, paletteCount t = s.card ^ 7 := by
  let R : Finset Row := univ.filter (fun r => ∀ j, r j ∈ s)
  have hCard : R.card = s.card ^ 7 := by
    let e : {r : Row // ∀ j, r j ∈ s} ≃ (Fin 7 → ↥s) := Equiv.subtypePiEquivPi
    rw [show R.card = Fintype.card {r : Row // ∀ j, r j ∈ s} from
      (Fintype.card_subtype _).symm, Fintype.card_congr e]
    simp
  have supported (r : Row) : colors r ⊆ s ↔ ∀ j, r j ∈ s := by simp [colors, image_subset_iff]
  have hMaps : (R : Set Row).MapsTo colors s.powerset := fun r hr =>
    mem_powerset.mpr ((supported r).mpr (mem_filter.mp hr).2)
  rw [← hCard, card_eq_sum_card_fiberwise hMaps]
  apply sum_congr rfl
  intro t ht
  unfold paletteCount
  congr 1
  ext r
  simp only [R, mem_filter, mem_univ, true_and]
  symm
  apply and_iff_right_of_imp
  intro he
  apply (supported r).mp
  rw [he]
  exact mem_powerset.mp ht

/-- Counts for an exact palette of zero, one, two, or three colors. -/
private def expected : ℕ → ℕ
  | 1 => 1
  | 2 => 126
  | 3 => 1806
  | _ => 0

private theorem expected_sum : ∀ s : Finset (Fin 3),
    ∑ t ∈ s.powerset, expected t.card = s.card ^ 7 := by decide

private theorem palette_formula (s : Finset (Fin 3)) : paletteCount s = expected s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h : ∑ t ∈ s.powerset.erase s, paletteCount t =
        ∑ t ∈ s.powerset.erase s, expected t.card := by
      apply sum_congr rfl
      intro t ht
      exact ih t (ssubset_of_subset_of_ne (mem_powerset.1 (mem_erase.1 ht).2) (mem_erase.1 ht).1)
    have hs := mem_powerset_self s
    have h₁ := (sum_erase_add _ paletteCount hs).trans (palette_sum s)
    have h₂ := (sum_erase_add _ (fun t => expected t.card) hs).trans (expected_sum s)
    omega

private theorem palette_total (n : ℕ) :
    ∑ s : Finset (Fin 3), expected s.card * (4 - s.card) ^ n = 1806 + 378 * 2 ^ n + 3 * 3 ^ n := by
  let size (s : Finset (Fin 3)) : Fin 4 := ⟨s.card, by simpa using Nat.lt_succ_of_le (card_le_univ s)⟩
  have sizes : ∀ k : Fin 4, (univ.filter fun s : Finset (Fin 3) => s.card = k.val).card =
      Nat.choose 3 k.val := by decide
  change (∑ s : Finset (Fin 3), expected (size s).val * (4 - (size s).val) ^ n) = _
  rw [← sum_fiberwise_of_maps_to' (g := size) (t := univ) (fun _ _ => mem_univ _)
    (fun k => expected k.val * (4 - k.val) ^ n)]
  simp only [sum_const, smul_eq_mul, Fin.ext_iff, size, sizes]
  norm_num [Fin.sum_univ_succ, expected, Nat.choose]
  ring

private theorem a_formula (n : ℕ) : a n = 1806 + 378 * 2 ^ n + 3 * 3 ^ n := by
  rw [a_eq, cnt_sum]
  simp only [W_pow, weight, used_card_colors]
  rw [← sum_fiberwise_of_maps_to' (g := colors) (t := univ) (fun _ _ => mem_univ _)
    (fun s => (4 - s.card) ^ n)]
  simp only [sum_const, smul_eq_mul]
  change (∑ s : Finset (Fin 3), paletteCount s * (4 - s.card) ^ n) = _
  simp only [palette_formula]
  exact palette_total n

private theorem closed : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 * (602 + 63 * 2 ^ (1 + n) + 3 ^ n) := by
  intro n _
  simp only [a_formula, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

private noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (c ^ ·)

private theorem geom_cancel (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, mul_comm (geom c) (C c)]
  cases n with
  | zero => simp [geom]
  | succ n => simp [geom, pow_succ, mul_comm]

/-- Sum the three geometric series in the closed form. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
      3 * X * (857 - 4027 * X + 4374 * X ^ 2) := by
  have h : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      X * (C 1806 * geom 1 + C 756 * geom 2 + C 9 * geom 3) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp [coeff_succ_X_mul, geom, a_formula, pow_succ]
      ring
  rw [h]
  have h₁ : geom 1 * (1 - X) = 1 := by simpa using geom_cancel 1
  have h₂ : geom 2 * (1 - 2 * X) = 1 := by simpa only [map_ofNat] using geom_cancel 2
  have h₃ : geom 3 * (1 - 3 * X) = 1 := by simpa only [map_ofNat] using geom_cancel 3
  simp only [map_ofNat]
  linear_combination 1806 * X * (1 - 2 * X) * (1 - 3 * X) * h₁ +
    756 * X * (1 - X) * (1 - 3 * X) * h₂ + 9 * X * (1 - X) * (1 - 2 * X) * h₃

/-- Controls: the entry's data. -/
theorem controls : a 1 = 2571 ∧ a 2 = 3345 ∧ a 3 = 4911 ∧ a 4 = 8097 ∧ a 5 = 14631 ∧ a 6 = 28185 ∧ a 7 = 56751 ∧ a 8 = 118257 ∧ a 9 = 254391 ∧ a 10 = 566025 ∧ a 11 = 1307391 ∧ a 12 = 3144417 ∧ a 13 = 7881351 ∧ a 14 = 20543865 ∧ a 15 = 55434831 ∧ a 16 = 153914577 ∧ a 17 = 436967511 ∧ a 18 = 1261353705 ∧ a 19 = 3684967071 ∧ a 20 = 10856716737 ∧ a 21 = 32173784871 ∧ a 22 = 95728627545 ∧ a 23 = 285600432111 := by
  norm_num [a_formula]

/-- The conjunction stated as `main`. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) * (1 - 2 * X) * (1 - 3 * X)) =
        3 * X * (857 - 4027 * X + 4374 * X ^ 2) ∧
      ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 3 * (602 + 63 * 2 ^ (1 + n) + 3 ^ n) :=
  ⟨gf, closed⟩

end OMA.S_oeis_a235882

theorem OMA.solution : type_of% @OMA.S_oeis_a235882.main :=
  OMA.S_oeis_a235882.conjecture
