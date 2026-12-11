import OMAReductions.R_Erdos102_erdos_102_R2

/-!
# Erdős 102 via exact four-point lines and lowering the collinearity bound

Maximize a weighted count of rich lines over subsets of the original set.
Deleting a point only destroys rich lines with exactly four points. Consequently
every point of a large maximizing subset lies on linearly many such lines.

A second observation lets us lower a collinearity bound one step at a time.
Each removed point destroys at most one four-point line through any surviving
point. Thus a small set meeting all lines of maximum multiplicity can be
deleted while preserving a linear minimum degree. Only when every such
transversal is large do we need a new geometric extraction in H2.
-/

-- Credit: @MMexicann
namespace OMA.R_Erdos102_erdos_102_R2_H2_R2

open EuclideanGeometry Erdos102 Filter
open scoped Classical

/-- Under a cap of four, some point lies on few four-point lines. -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    (∀ L, IsLine L → pointsOn P L ≤ 4) →
    ∃ x ∈ P, b * {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.ncard < P.card

/-- Suppose the m-point lines persist after any deletion of at most 1/(2b)
of the points. Find a subset with no m-point lines that retains quadratically
many of the original four-point lines. The subset may discard most points. -/
def H2 : Prop :=
  ∀ b m : ℕ, 0 < b → 5 ≤ m → ∃ C N : ℕ, 0 < C ∧ ∀ P : Finset ℝ², N ≤ P.card →
    (∀ L, IsLine L → pointsOn P L ≤ m) →
    (∀ x ∈ P, P.card ≤ b *
      {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.ncard) →
    (∀ Q ⊆ P, 2 * b * (P \ Q).card ≤ P.card → ∃ L, IsLine L ∧ m ≤ pointsOn Q L) →
    ∃ A ⊆ P, (∀ L, IsLine L → pointsOn A L < m) ∧ P.card ^ 2 ≤ C *
      {L : AffineSubspace ℝ ℝ² | IsLine L ∧ pointsOn P L = 4 ∧ pointsOn A L = 4}.ncard

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos102.erdos_102.variants.five.R1.H1.R1.H1.R1.H2.lean#L16-L22 (via LTS Wiki)
theorem span_eq {L : AffineSubspace ℝ ℝ²} {x y : ℝ²} (hL : IsLine L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) : line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_pair_le_of_mem_of_mem hx hy
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [hL, direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  · exact ⟨x, left_mem_affineSpan_pair ℝ x y⟩

private theorem rich_cover (P : Finset ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < pointsOn P L} ⊆
      ((P.product P).image (fun t => line[ℝ, t.1, t.2]) : Set (AffineSubspace ℝ ℝ²)) := by
  rintro L ⟨hL, h⟩
  unfold pointsOn at h
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_trans (by decide : 1 < 3) h)
  obtain ⟨hxP, hxL⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP, hyL⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hxP, hyP⟩,
    span_eq hL hxy hxL hyL⟩

private theorem covered_rich_finite (P : Finset ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ 3 < pointsOn P L}.Finite :=
  Set.Finite.subset (Finset.finite_toSet _) (rich_cover P)

private theorem rich_bound (P : Finset ℝ²) : richLineCount P ≤ P.card ^ 2 := by
  refine (Set.ncard_le_ncard (rich_cover P) (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, pow_two]
  exact Finset.card_image_le.trans_eq (Finset.card_product _ _)

private theorem four_finite (P : Finset ℝ²) (x : ℝ²) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.Finite :=
  (covered_rich_finite P).subset fun L ⟨hL, _, h⟩ => ⟨hL, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos102.erdos_102.variants.five.R1.H1.R1.H2.lean#L81-L105 (via LTS Wiki)
-- Lines with at least five points survive the deletion even if they contain x.
private theorem rich_erase (P : Finset ℝ²) (x : ℝ²) :
    richLineCount P ≤ richLineCount (P.erase x) +
      {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.ncard := by
  unfold richLineCount
  refine (Set.ncard_le_ncard ?_
    ((covered_rich_finite (P.erase x)).union (four_finite P x))).trans (Set.ncard_union_le _ _)
  rintro L ⟨hL, h⟩
  by_cases hx : x ∈ P.filter (· ∈ L)
  · by_cases h4 : pointsOn P L = 4
    · exact Or.inr ⟨hL, (Finset.mem_filter.mp hx).2, h4⟩
    refine Or.inl ⟨hL, ?_⟩
    unfold pointsOn at h h4 ⊢
    rw [Finset.filter_erase, Finset.card_erase_of_mem hx]
    omega
  · refine Or.inl ⟨hL, ?_⟩
    unfold pointsOn at h ⊢
    rwa [Finset.filter_erase, Finset.erase_eq_of_notMem hx]


-- The peeling argument for the five-point variant motivates this score.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos102.erdos_102.variants.five.R1.H1.R1.H2.lean#L107-L163 (via LTS Wiki)
lemma core (P : Finset ℝ²) (b : ℕ) (h : P.card ^ 2 ≤ b * richLineCount P) :
    ∃ Q ⊆ P, P.card ^ 2 ≤ 2 * b * Q.card ^ 2 ∧
      ∀ x ∈ Q, P.card ≤ 2 * b *
        {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn Q L = 4}.ncard := by
  let score (Q : Finset ℝ²) := 2 * b * richLineCount Q + P.card * (P.card - Q.card)
  have hP : P ∈ P.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨Q, hQ, hmax⟩ := Finset.exists_max_image P.powerset score ⟨P, hP⟩
  have hsub := Finset.mem_powerset.mp hQ
  refine ⟨Q, hsub, ?_, ?_⟩
  · have hstart := hmax P hP
    simp only [score, Nat.sub_self, mul_zero, add_zero] at hstart
    have htwice : P.card ^ 2 + P.card ^ 2 ≤ 2 * b * richLineCount P := by
      rw [← two_mul, mul_assoc]
      exact Nat.mul_le_mul_left 2 h
    have hcost : P.card * (P.card - Q.card) ≤ P.card ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine le_trans ?_ (Nat.mul_le_mul_left (2 * b) (rich_bound Q))
    omega
  · intro x hx
    have he := hmax (Q.erase x) (Finset.mem_powerset.mpr ((Finset.erase_subset x Q).trans hsub))
    have hd : P.card - (Q.erase x).card = P.card - Q.card + 1 := by
      have hcard := Finset.card_le_card hsub
      have herase := Finset.card_erase_add_one hx
      omega
    dsimp only [score] at he
    rw [hd, Nat.mul_add, Nat.mul_one] at he
    have hloss := Nat.mul_le_mul_left (2 * b) (rich_erase Q x)
    rw [Nat.mul_add] at hloss
    omega

private theorem stable (P Q : Finset ℝ²) (h : Q ⊆ P) {x : ℝ²} (hx : x ∈ Q) :
    {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.ncard ≤
      {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn Q L = 4}.ncard +
        (P \ Q).card := by
  let B : Finset (AffineSubspace ℝ ℝ²) := (P \ Q).image (fun y => line[ℝ, x, y])
  let S := {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn Q L = 4}
  have sub : {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4} ⊆
      S ∪ (B : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨hL, hxl, hp⟩
    by_cases hw : ∃ y ∈ P \ Q, y ∈ L
    · obtain ⟨y, hy, hyl⟩ := hw
      have hxy : x ≠ y := by
        rintro rfl
        exact (Finset.mem_sdiff.mp hy).2 hx
      right
      exact Finset.mem_image.mpr ⟨y, hy, span_eq hL hxy hxl hyl⟩
    · left
      refine ⟨hL, hxl, ?_⟩
      have he : P.filter (fun y => y ∈ L) = Q.filter (fun y => y ∈ L) := by
        ext y
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hy, hyl⟩
          refine ⟨?_, hyl⟩
          by_contra hn
          exact hw ⟨y, Finset.mem_sdiff.mpr ⟨hy, hn⟩, hyl⟩
        · exact fun ⟨hy, hyl⟩ => ⟨h hy, hyl⟩
      simpa only [pointsOn, he] using hp
  calc
    _ ≤ (S ∪ (B : Set (AffineSubspace ℝ ℝ²))).ncard :=
      Set.ncard_le_ncard sub ((four_finite Q x).union B.finite_toSet)
    _ ≤ S.ncard + (B : Set (AffineSubspace ℝ ℝ²)).ncard := Set.ncard_union_le _ _
    _ ≤ S.ncard + (P \ Q).card := by
      rw [Set.ncard_coe_finset]
      exact Nat.add_le_add le_rfl Finset.card_image_le

private theorem large {n b s t : ℕ} (h : n ^ 2 ≤ b * s ^ 2) (hn : b * t ^ 2 < n) :
    t ≤ s := by
  by_contra! hsmall
  have hbound := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall.le 2))
  rw [pow_two n] at hbound
  exact hn.not_ge ((Nat.le_mul_of_pos_right n (by omega : 0 < n)).trans hbound)

private theorem mono_points {P Q : Finset ℝ²} (h : Q ⊆ P) (L : AffineSubspace ℝ ℝ²) :
    pointsOn Q L ≤ pointsOn P L :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

/-- Lower the cap either by a small deletion, using stability, or by extracting
a dense subset and maximizing the score again. -/
theorem exclude (base : H1) (step : H2) (m : ℕ) (hm : 4 ≤ m) :
    ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
      (∀ L, IsLine L → pointsOn P L ≤ m) →
      (∀ x ∈ P, P.card ≤ b *
        {L : AffineSubspace ℝ ℝ² | IsLine L ∧ x ∈ L ∧ pointsOn P L = 4}.ncard) → False := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro b hb
    obtain ⟨N, hN⟩ := base b hb
    refine ⟨N, fun P hP cap deg => ?_⟩
    obtain ⟨x, hx, hlow⟩ := hN P hP cap
    exact hlow.not_ge (deg x hx)
  | succ m hm ih =>
    intro b hb
    obtain ⟨N, hN⟩ := ih (2 * b) (by omega)
    obtain ⟨C, K, hC, hK⟩ := step b (m + 1) hb (by omega)
    obtain ⟨T, hT⟩ := ih (2 * C) (by omega)
    let D := 2 * C * T ^ 2 + 1
    refine ⟨max (max K (2 * N)) (C * D ^ 2 + 1), fun P hP cap deg => ?_⟩
    by_cases robust : ∀ Q ⊆ P, 2 * b * (P \ Q).card ≤ P.card →
        ∃ L, IsLine L ∧ m + 1 ≤ pointsOn Q L
    · obtain ⟨A, hA, low, many⟩ := hK P (by omega) cap deg robust
      have count : P.card ^ 2 ≤ C * richLineCount A := by
        refine many.trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard ?_ (covered_rich_finite A)))
        exact fun L ⟨hL, _, h4⟩ => ⟨hL, by omega⟩
      have big : D ≤ A.card :=
        large (count.trans (Nat.mul_le_mul_left C (rich_bound A))) (by omega)
      have hd := (Nat.pow_le_pow_left (Finset.card_le_card hA) 2).trans count
      obtain ⟨R, hR, hsize, hdeg⟩ := core A C hd
      apply hT R (large hsize big)
      · exact fun L hL => (mono_points hR L).trans (Nat.le_of_lt_succ (low L hL))
      · exact fun x hx => (Finset.card_le_card hR).trans (hdeg x hx)
    push_neg at robust
    obtain ⟨Q, hQ, hdel, hcap⟩ := robust
    have hd := (Nat.mul_le_mul_right (P \ Q).card (show 2 ≤ 2 * b by omega)).trans hdel
    have he := Finset.card_sdiff_of_subset hQ
    apply hN Q (by omega) (fun L hL => Nat.le_of_lt_succ (hcap L hL))
    intro x hx
    have hxP := deg x (hQ hx)
    have hsub := Finset.card_le_card hQ
    have hs := Nat.mul_le_mul_left b (stable P Q hQ hx)
    rw [Nat.mul_add] at hs
    rw [mul_assoc] at hdel ⊢
    omega

theorem main : H1 → H2 → OMA.R_Erdos102_erdos_102_R2.H2 := by
  intro base step k M
  obtain ⟨N, hN⟩ := exclude base step (M + 4) (by omega) (2 * (k + 1)) (by omega)
  filter_upwards [eventually_ge_atTop (2 * (k + 1) * N ^ 2 + 1)] with n hn
  apply (le_h_iff _ _ _).mpr
  rintro P ⟨hP, hr⟩
  have hd : P.card ^ 2 ≤ (k + 1) * richLineCount P := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at hr
    rw [hP]
    exact_mod_cast hr
  obtain ⟨Q, hQ, hsize, deg⟩ := core P (k + 1) hd
  have hlarge : N ≤ Q.card := large hsize (by omega)
  by_contra! hbad
  apply hN Q hlarge
  · intro L hL
    have := (mono_points hQ L).trans_lt (hbad L hL)
    omega
  · exact fun x hx => (Finset.card_le_card hQ).trans (deg x hx)

end OMA.R_Erdos102_erdos_102_R2_H2_R2
