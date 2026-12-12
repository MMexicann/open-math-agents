import OMAStatements.S_mo_267820

/-!
# A non-Hausdorff manifold with no metric tensor, in every positive dimension

Source: https://mathoverflow.net/questions/267820
Credit: @MMexicann

Use two sheets and identify the complements of their coordinate hyperplanes.
On one side glue by the identity, on the other by a homothety of ratio two.
At the two origins, continuity would force both equality and a factor of four
between the two bilinear forms. Thus even a continuous metric is impossible.
-/

open Filter Set Topology OMA.S_mo_267820
open scoped ContDiff
noncomputable section

namespace Mo267820

variable {n : ℕ}

abbrev Double (n : ℕ) := Model n ⊕ (Fin n → ℝ)

def seam (n : ℕ) : Set (Model n) := {x | x.1 ≠ 0}

def change (c : ℝ) (x : Model n) : Model n := if 0 < x.1 then c • x else x

lemma change_fst {c : ℝ} (hc : 0 < c) (x : Model n) :
    (change c x).1 = 0 ↔ x.1 = 0 := by
  unfold change
  split
  · simp [hc.ne']
  · rfl

lemma cancel {a b : ℝ} (hb : 0 < b) (hab : a * b = 1) (x : Model n) :
    change a (change b x) = x := by
  by_cases hx : 0 < x.1
  · have hy : 0 < (b • x).1 := mul_pos hb hx
    simp only [change, ite_eq_left hx, ite_eq_left hy, smul_smul, hab, one_smul]
  · simp [change, hx]

def left (x : Model n) : Double n := Sum.inl x

def right (y : Model n) : Double n :=
  if y.1 = 0 then Sum.inr y.2 else Sum.inl (change (1/2) y)

lemma left_inj : Function.Injective (left (n := n)) := Sum.inl_injective

lemma right_inj : Function.Injective (right (n := n)) := by
  intro x y he
  unfold right at he
  split at he <;> split at he
  · rename_i hx hy
    exact Prod.ext (hx.trans hy.symm) (Sum.inr.inj he)
  · contradiction
  · contradiction
  · have e := congrArg (change 2) (Sum.inl.inj he)
    simpa only [cancel (a := 2) (b := 1/2) (by norm_num) (by norm_num)] using e

lemma rel_left (x : Model n) (hx : x.1 ≠ 0) : right (change 2 x) = left x := by
  have hn := (change_fst (show (0:ℝ) < 2 by norm_num) x).not.mpr hx
  rw [right, ite_eq_right hn, cancel (by norm_num) (by norm_num)]
  rfl

lemma rel_right (x : Model n) (hx : x.1 ≠ 0) : left (change (1/2) x) = right x := by
  rw [right, ite_eq_right hx]
  rfl

lemma left_dom : (left (n := n)) ⁻¹' range right = seam n := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    unfold right left at hy
    split at hy
    · contradiction
    · rename_i h
      rw [← Sum.inl.inj hy]
      exact (change_fst (show (0:ℝ) < 1 / 2 by norm_num) y).not.mpr h
  · exact fun hx => ⟨_, rel_left x hx⟩

lemma right_dom : (right (n := n)) ⁻¹' range left = seam n := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    change x.1 ≠ 0
    intro hx
    rw [right, ite_eq_left hx] at hy
    contradiction
  · exact fun hx => ⟨_, rel_right x hx⟩

lemma covers : range (left (n := n)) ∪ range right = univ := by
  apply eq_univ_of_forall
  rintro (x | v)
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨(0,v), by simp [right]⟩




lemma linear_pos {x : Model n} (hx : 0 < x.1) (c : ℝ) :
    change c =ᶠ[𝓝 x] (c • (id : Model n → Model n)) := by
  filter_upwards [((isOpen_lt continuous_const continuous_fst).mem_nhds hx : {y : Model n | 0 < y.1} ∈ 𝓝 x)] with y hy
  exact ite_eq_left hy

lemma linear_neg {x : Model n} (hx : x.1 < 0) (c : ℝ) :
    change c =ᶠ[𝓝 x] (id : Model n → Model n) := by
  filter_upwards [((isOpen_lt continuous_fst continuous_const).mem_nhds hx : {y : Model n | y.1 < 0} ∈ 𝓝 x)] with y hy
  exact ite_eq_right (not_lt.mpr (le_of_lt hy))

lemma smooth (c : ℝ) : ContDiffOn ℝ ∞ (change (n := n) c) (seam n) := by
  intro x hx
  rcases lt_or_gt_of_ne (show x.1 ≠ 0 from hx) with h | h
  · exact (contDiffAt_id.congr_of_eventuallyEq (linear_neg h c)).contDiffWithinAt
  · exact (((contDiff_id.const_smul c).contDiffAt).congr_of_eventuallyEq
      (linear_pos h c)).contDiffWithinAt

lemma cross_open {M : Type} {i j : Model n → M} {c : ℝ}
    (hj : Function.Injective j) (hd : i ⁻¹' range j = seam n)
    (hij : ∀ x : Model n, x.1 ≠ 0 → j (change c x) = i x)
    {s : Set (Model n)} (hs : IsOpen s) : IsOpen (i ⁻¹' (j '' s)) := by
  have he : i ⁻¹' (j '' s) = seam n ∩ (change c ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      have hx : x ∈ seam n := hd ▸ (show x ∈ i ⁻¹' range j from ⟨y, he⟩)
      exact ⟨hx, show change c x ∈ s from (hj ((hij x hx).trans he.symm)).symm ▸ hy⟩
    · exact fun h => ⟨_, h.2, hij x h.1⟩
  rw [he]
  exact (smooth c).continuousOn.isOpen_inter_preimage
    (isOpen_ne_fun continuous_fst continuous_const) hs

lemma quotient_data {M : Type} [TopologicalSpace M] {i j : Model n → M}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hi' : i ⁻¹' range j = seam n) (hj' : j ⁻¹' range i = seam n)
    (hij : ∀ x : Model n, x.1 ≠ 0 → j (change 2 x) = i x)
    (hji : ∀ x : Model n, x.1 ≠ 0 → i (change (1/2) x) = j x)
    (hc : range i ∪ range j = univ)
    (ho : ∀ s : Set M, IsOpen s ↔ IsOpen (i ⁻¹' s) ∧ IsOpen (j ⁻¹' s)) :
    SecondCountableTopology M ∧ T1Space M ∧ IsConnected (univ : Set M) ∧
    SmoothAtlas i j (change 2) (change (1/2)) := by
  have ci : Continuous i := continuous_def.mpr fun s h => ((ho s).mp h).1
  have cj : Continuous j := continuous_def.mpr fun s h => ((ho s).mp h).2
  have oi : IsOpenMap i := by
    intro s hs
    rw [ho, preimage_image_eq _ hi]
    exact ⟨hs, cross_open hi hj' hji hs⟩
  have oj : IsOpenMap j := by
    intro s hs
    rw [ho, preimage_image_eq _ hj]
    exact ⟨cross_open hj hi' hij hs, hs⟩
  refine ⟨?_, ?_, ?_, isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨ci, hi, oi⟩,
    isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨cj, hj, oj⟩, hc, ?_, ?_⟩
  · have hq : IsOpenQuotientMap (Sum.elim i j) := by
      refine ⟨?_, continuous_sumElim.mpr ⟨ci, cj⟩, isOpenMap_sum.mpr ⟨oi, oj⟩⟩
      intro p
      have hp : p ∈ range i ∪ range j := by rw [hc]; trivial
      rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr x, rfl⟩
    exact hq.secondCountableTopology
  · constructor
    intro x
    rw [← isOpen_compl_iff, ho, preimage_compl, preimage_compl]
    exact ⟨((subsingleton_singleton.preimage hi).isClosed).isOpen_compl,
      ((subsingleton_singleton.preimage hj).isClosed).isOpen_compl⟩
  · rw [← hc]
    have hp : (1:ℝ) ≠ 0 := one_ne_zero
    exact IsConnected.union ⟨i (1, 0), ⟨_, rfl⟩, ⟨_, hij (1, 0) hp⟩⟩
      (isConnected_range ci) (isConnected_range cj)
  · exact ⟨fun x hx => hij x (show x ∈ seam n by rw [← hi']; exact hx),
      hi'.symm ▸ smooth 2⟩
  · exact ⟨fun x hx => hji x (show x ∈ seam n by rw [← hj']; exact hx),
      hj'.symm ▸ smooth (1/2)⟩

def axis (n : ℕ) (t : ℝ) : Model n := (t, 0)

lemma ray_limit (n : ℕ) {s : Set ℝ} :
    Tendsto (axis n) (𝓝[s] 0) (𝓝 0) := by
  have h : Continuous (axis n) := continuous_id.prodMk continuous_const
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

lemma nonhausdorff {M : Type} [TopologicalSpace M] {i j : Model n → M}
    (hi : Continuous i) (hj : Continuous j)
    (hd : i ⁻¹' range j = seam n)
    (hij : ∀ x : Model n, x.1 ≠ 0 → j (change 2 x) = i x) : ¬ T2Space M := by
  intro hM
  have he : j ∘ axis n =ᶠ[𝓝[<] (0 : ℝ)] i ∘ axis n := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : (axis n t).1 < 0 := ht
    simpa only [Function.comp_apply, change, ite_eq_right (not_lt.mpr h.le)] using
      hij (axis n t) h.ne
  have heq : i 0 = j 0 :=
    tendsto_nhds_unique ((hi.tendsto 0).comp (ray_limit n (s := Iio 0)))
      (((hj.tendsto 0).comp (ray_limit n)).congr' he)
  have han : (0 : Model n) ∈ i ⁻¹' range j := ⟨0, heq.symm⟩
  rw [hd] at han
  exact han rfl

lemma obstruction {M : Type} {i j : Model n → M}
    (hd : i ⁻¹' range j = seam n) : ¬ AdmitsMetric i j (change 2) := by
  rintro ⟨g, f, hg, hf, he⟩
  have hl (u v : Model n) : g 0 u v = f 0 u v := by
    have heq : (fun t => g (axis n t) u v) =ᶠ[𝓝[<] (0:ℝ)] (fun t => f (axis n t) u v) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (axis n t).1 < 0 := ht
      have hx : axis n t ∈ i ⁻¹' range j := by rw [hd]; exact ht'.ne
      rw [he _ hx, (linear_neg ht' 2).fderiv_eq, fderiv_id,
        (linear_neg ht' 2).eq_of_nhds]
      rfl
    exact tendsto_nhds_unique
      ((((hg.1 u v).tendsto 0).comp (ray_limit n (s := Iio 0))).congr' heq)
      (((hf.1 u v).tendsto 0).comp (ray_limit n))
  have hr (u v : Model n) : g 0 u v = f 0 ((2:ℝ) • u) ((2:ℝ) • v) := by
    have heq : (fun t => g (axis n t) u v) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t => f ((2:ℝ) • axis n t) ((2:ℝ) • u) ((2:ℝ) • v)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < (axis n t).1 := ht
      have hx : axis n t ∈ i ⁻¹' range j := by rw [hd]; exact ht'.ne'
      rw [he _ hx, (linear_pos ht' 2).fderiv_eq,
        fderiv_const_smul differentiableAt_id, fderiv_id,
        (linear_pos ht' 2).eq_of_nhds]
      rfl
    have htwo : Tendsto (fun t => (2:ℝ) • axis n t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [smul_zero] using (ray_limit n (s := Ioi 0)).const_smul (2:ℝ)
    exact tendsto_nhds_unique
      ((((hg.1 u v).tendsto 0).comp (ray_limit n (s := Ioi 0))).congr' heq)
      (((hf.1 _ _).tendsto 0).comp htwo)
  have hz (u v : Model n) : g 0 u v = 0 := by
    have e := hr u v
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at e
    linarith [hl u v]
  have h := hg.2.2 0 (axis n 1) (hz (axis n 1))
  exact one_ne_zero (congrArg Prod.fst h)

end Mo267820

open Mo267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  intro n
  let τ : TopologicalSpace (Double n) :=
    TopologicalSpace.coinduced left inferInstance ⊔ TopologicalSpace.coinduced right inferInstance
  have ho : ∀ s : Set (Double n), @IsOpen _ τ s ↔
      IsOpen (left ⁻¹' s) ∧ IsOpen (right ⁻¹' s) := fun _ => Iff.rfl
  obtain ⟨hsc, ht, hconn, ha⟩ := @quotient_data n (Double n) τ left right
    left_inj right_inj left_dom right_dom rel_left rel_right covers ho
  exact ⟨Double n, τ, left, right, _, _, hsc, ht, hconn,
    @nonhausdorff n (Double n) τ left right ha.1.continuous ha.2.1.continuous left_dom rel_left,
    ha, obstruction left_dom⟩
