import OMAStatements.S_mo_92320

/-!
# The absolute quotient for cofinite-domain functions

Source: https://mathoverflow.net/questions/92320 (Douglas Somerset)
Credit: @MMexicann

K. P. Hart's answer on the source page uses the inverse system of all finite
punctures and Stone–Weierstrass. Here we verify the proposed absolute quotient
itself using only one-point punctures. Urysohn cutoffs split arbitrary finite
exceptional sets, so these one-point coordinates already suffice.
-/

open Filter Set Topology OMA.S_mo_92320
noncomputable section

namespace Mo92320

variable {X Y Q : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]

section Projection
variable [CompactSpace X] [T2Space X]

lemma project_unit {x : X} (z : Punct x) : project x (stoneCechUnit z) = z.val :=
  congrFun (stoneCechExtend_extends (continuous_subtype_val (p := fun y => y ∈ ({x}ᶜ : Set X)))) z

lemma necessity (h : C(Y, X)) (hh : AbsoluteMap h) (hq : ProposedQuotient h) (x : X) :
    Dense ({x}ᶜ : Set X) := by
  obtain ⟨l, hl, _⟩ := hq
  have hp : Function.Surjective (project x) := by
    intro z
    obtain ⟨y, rfl⟩ := hh.1 z
    exact ⟨l x y, hl x y⟩
  have hd := hp.denseRange.comp denseRange_stoneCechUnit (project x).continuous
  have he : project x ∘ stoneCechUnit = (Subtype.val : Punct x → X) := funext project_unit
  rw [he] at hd
  change Dense (range (Subtype.val : Punct x → X)) at hd
  rwa [Subtype.range_val] at hd

lemma project_surj (x : X) (hx : Dense ({x}ᶜ : Set X)) :
    Function.Surjective (project x) := by
  have hs : ({x}ᶜ : Set X) ⊆ range (project x) :=
    fun z hz => ⟨_, project_unit (x := x) ⟨z, hz⟩⟩
  exact fun z => closure_minimal hs (isCompact_range (project x).continuous).isClosed (hx z)

/-- Over the punctured open set the canonical extension has singleton fibers. -/
lemma unique_lift {x : X} (w : StoneCech (Punct x)) (z : Punct x)
    (hw : project x w = z.val) : w = stoneCechUnit z := by
  by_contra hn
  obtain ⟨U, V, hu, hv, hwU, hzV, hd⟩ := t2_separation hn
  let W := (Subtype.val : Punct x → X) '' (stoneCechUnit ⁻¹' V)
  have hopen : IsOpen W := isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap
    _ (hv.preimage continuous_stoneCechUnit)
  have hwW : project x w ∈ W := ⟨z, hzV, hw.symm⟩
  obtain ⟨p, hpU, hpW⟩ := denseRange_stoneCechUnit.exists_mem_open
    (hu.inter (hopen.preimage (project x).continuous)) ⟨w, hwU, hwW⟩
  obtain ⟨t, ht, he⟩ := hpW
  have ht' : t = p := Subtype.ext (he.trans (project_unit p))
  subst t
  exact disjoint_left.mp hd hpU ht

end Projection

lemma finite_dense [T1Space X] (h : ∀ x : X, Dense ({x}ᶜ : Set X))
    (s : Set X) (hs : s.Finite) : Dense sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ hs ih =>
    rw [show insert a s = ({a} : Set X) ∪ s by ext; simp, compl_union]
    exact (h a).inter_of_isOpen_left ih isClosed_singleton.isOpen_compl

lemma preimage_dense [CompactSpace Y] [T2Space X] (h : C(Y, X)) (hh : AbsoluteMap h)
    {s : Set X} (hs : Dense s) : Dense (h ⁻¹' s) := by
  rw [dense_iff_inter_open]
  intro U hu hne
  have hc : IsClosed (h '' Uᶜ) := (hu.isClosed_compl.isCompact.image h.continuous).isClosed
  have hn : (h '' Uᶜ)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro he
    have hu' := hh.2 _ hu.isClosed_compl he
    obtain ⟨y, hy⟩ := hne
    exact (show y ∈ Uᶜ by rw [hu']; trivial) hy
  obtain ⟨x, hx, hx'⟩ := hs.inter_open_nonempty _ hc.isOpen_compl hn
  obtain ⟨y, rfl⟩ := hh.1 x
  exact ⟨y, by by_contra hy; exact hx ⟨y, hy, rfl⟩, hx'⟩

/-- A single puncture suffices for every bounded function continuous off that point. -/
lemma lift_one (p : C(Q, X)) (a : X)
    (c : C(Q, StoneCech (Punct a)))
    (hc : ∀ z (hz : p z ≠ a), c z = stoneCechUnit (⟨p z, hz⟩ : Punct a))
    (f : X → ℂ) (hf : ContinuousOn f ({a}ᶜ : Set X))
    (R : ℝ) (hb : ∀ x, ‖f x‖ ≤ R) :
    ∃ u : C(Q, ℂ), Represents p {a} f u := by
  let B := Metric.closedBall (0 : ℂ) R
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let g : Punct a → B := fun z => ⟨f z.val, by
    change dist (f z.val) 0 ≤ R
    rw [dist_zero_right]; exact hb z.val⟩
  have hg : Continuous g := hf.domRestrict.subtype_mk _
  let F : C(Q, ℂ) := ⟨fun z => (stoneCechExtend hg (c z)).val,
    continuous_subtype_val.comp ((continuous_stoneCechExtend hg).comp c.continuous)⟩
  refine ⟨F, fun z hz => ?_⟩
  change (stoneCechExtend hg (c z)).val = f (p z)
  rw [hc z hz]
  exact congrArg Subtype.val
    (congrFun (stoneCechExtend_extends hg) (⟨p z, hz⟩ : Punct a))

lemma vanish_mul {f : X → ℂ} {g : X → ℂ} {x : X} {R : ℝ}
    (hf : Continuous f) (hx : f x = 0) (hg : ∀ a, ‖g a‖ ≤ R) :
    ContinuousAt (fun a => f a * g a) x := by
  have h := hf.tendsto x
  rw [hx] at h
  have hb : IsBoundedUnder (· ≤ ·) (𝓝 x) ((fun y : ℂ => ‖y‖) ∘ g) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hg)
  simpa only [ContinuousAt, hx, zero_mul] using h.zero_mul_isBoundedUnder_le hb

lemma lift_finite [NormalSpace X] [T1Space X]
    (p : C(Q, X)) (c : ∀ a : X, C(Q, StoneCech (Punct a)))
    (hc : ∀ a z (hz : p z ≠ a), c a z = stoneCechUnit (⟨p z, hz⟩ : Punct a))
    (s : Set X) (hs : s.Finite) (f : X → ℂ) (hf : ContinuousOn f sᶜ)
    (R : ℝ) (hb : ∀ x, ‖f x‖ ≤ R) :
    ∃ u : C(Q, ℂ), Represents p s f u := by
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty =>
    have h : Continuous f := by simpa using hf
    exact ⟨⟨f ∘ p, h.comp p.continuous⟩, fun _ _ => rfl⟩
  | @insert a s ha hs ih =>
    obtain ⟨b, hb0, hb1, hbi⟩ := exists_continuous_zero_one_of_isClosed hs.isClosed
      (show IsClosed ({a} : Set X) from isClosed_singleton) (disjoint_singleton_right.mpr ha)
    let d : X → ℂ := fun y => b y
    have hd : Continuous d := Complex.continuous_ofReal.comp b.continuous
    have hd' : Continuous (fun y => 1 - d y) := continuous_const.sub hd
    have hrest (y : X) (hya : y ≠ a) (hys : y ∉ s) : ContinuousAt f y :=
      hf.continuousAt ((hs.insert a).isClosed.isOpen_compl.mem_nhds
        (show y ∉ insert a s from fun h => (mem_insert_iff.mp h).elim hya hys))
    have h1 : ContinuousOn (fun y => d y * f y) ({a}ᶜ : Set X) := by
      intro y hy
      by_cases hys : y ∈ s
      · have hbz : b y = 0 := hb0 hys
        exact (vanish_mul hd (by simp [d, hbz]) hb).continuousWithinAt
      · exact (hd.continuousAt.mul (hrest y hy hys)).continuousWithinAt
    have h2 : ContinuousOn (fun y => (1 - d y) * f y) sᶜ := by
      intro y hy
      by_cases hya : y = a
      · subst y
        have hbo : b a = 1 := hb1 (mem_singleton a)
        exact (vanish_mul hd' (by simp [d, hbo]) hb).continuousWithinAt
      · exact (hd'.continuousAt.mul (hrest y hya hy)).continuousWithinAt
    obtain ⟨u, hu⟩ := lift_one p a (c a) (hc a) _ h1 R (by
      intro y
      have hby : ‖d y‖ ≤ 1 := by
        simpa [d, Complex.norm_real, abs_of_nonneg (hbi y).1] using (hbi y).2
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hby).trans (hb y))
    obtain ⟨v, hv⟩ := ih _ h2 (by
      intro y
      have hby : ‖1 - d y‖ ≤ 1 := by
        rw [show 1 - d y = ((1 - b y : ℝ) : ℂ) by simp [d],
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hbi y).2)]
        exact sub_le_self _ (hbi y).1
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hby).trans (hb y))
    refine ⟨u + v, fun z hz => ?_⟩
    rw [ContinuousMap.add_apply, hu z (fun h => hz (Or.inl h)),
      hv z (fun h => hz (Or.inr h))]
    simp only [sub_mul, one_mul, add_sub_cancel]

def algebra (p : C(Q, X)) : StarSubalgebra ℂ C(Q, ℂ) where
  carrier := {u | CofiniteFunction p u}
  zero_mem' := ⟨∅, finite_empty, fun _ => 0, continuousOn_const, fun _ _ => rfl⟩
  one_mem' := ⟨∅, finite_empty, fun _ => 1, continuousOn_const, fun _ _ => rfl⟩
  algebraMap_mem' := fun c =>
    ⟨∅, finite_empty, fun _ => c, continuousOn_const, fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨s, hs, f, hf, hu⟩ ⟨t, ht, g, hg, hv⟩
    refine ⟨s ∪ t, hs.union ht, fun x => f x + g x,
      (hf.mono (compl_subset_compl.mpr subset_union_left)).add
        (hg.mono (compl_subset_compl.mpr subset_union_right)), ?_⟩
    exact fun z hz => congrArg₂ (· + ·)
      (hu z (fun h => hz (Or.inl h))) (hv z (fun h => hz (Or.inr h)))
  mul_mem' := by
    rintro u v ⟨s, hs, f, hf, hu⟩ ⟨t, ht, g, hg, hv⟩
    refine ⟨s ∪ t, hs.union ht, fun x => f x * g x,
      (hf.mono (compl_subset_compl.mpr subset_union_left)).mul
        (hg.mono (compl_subset_compl.mpr subset_union_right)), ?_⟩
    exact fun z hz => congrArg₂ (· * ·)
      (hu z (fun h => hz (Or.inl h))) (hv z (fun h => hz (Or.inr h)))
  star_mem' := by
    rintro u ⟨s, hs, f, hf, hu⟩
    exact ⟨s, hs, star f, hf.star, fun z hz => congrArg star (hu z hz)⟩

lemma scalar_separator {Z : Type} [TopologicalSpace Z] [T4Space Z] {a b : Z} (h : a ≠ b) :
    ∃ f : C(Z, ℂ), f a ≠ f b := by
  obtain ⟨v, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed
    (show IsClosed ({a} : Set Z) from isClosed_singleton)
    (show IsClosed ({b} : Set Z) from isClosed_singleton)
    (disjoint_singleton.mpr h)
  have va : v a = 0 := h0 (mem_singleton a)
  have vb : v b = 1 := h1 (mem_singleton b)
  exact ⟨⟨fun z => v z, Complex.continuous_ofReal.comp v.continuous⟩,
    by simp [va, vb]⟩

lemma dense_algebra [T4Space X] [CompactSpace Q]
    (p : C(Q, X)) (c : ∀ a : X, C(Q, StoneCech (Punct a)))
    (hc : ∀ a z (hz : p z ≠ a), c a z = stoneCechUnit (⟨p z, hz⟩ : Punct a))
    (hsep : ∀ z w, p z = p w → c (p z) z = c (p z) w → z = w) :
    Dense {u : C(Q, ℂ) | CofiniteFunction p u} := by
  classical
  have hs : (algebra p).toSubalgebra.SeparatesPoints := by
    intro z w hzw
    by_cases h : p z = p w
    · let a := p z
      have hn : c a z ≠ c a w := fun he => hzw (hsep z w h he)
      obtain ⟨v, hv⟩ := scalar_separator hn
      let g : X → ℂ := fun x => if hx : x ≠ a then
        v (stoneCechUnit (⟨x, hx⟩ : Punct a)) else 0
      have cg : ContinuousOn g ({a}ᶜ : Set X) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have he : ({a}ᶜ : Set X).domRestrict g = v ∘ stoneCechUnit (α := Punct a) := by
          funext x
          exact dite_eq_left x.property
        rw [he]
        exact v.continuous.comp continuous_stoneCechUnit
      refine ⟨_, ⟨v.comp (c a), ?_, rfl⟩, hv⟩
      change CofiniteFunction p (v.comp (c a))
      refine ⟨{a}, finite_singleton a, g, cg, fun y hy => ?_⟩
      have hya : p y ≠ a := hy
      simp [g, hc a y hya, hya]
    · obtain ⟨v, hv⟩ := scalar_separator h
      refine ⟨_, ⟨v.comp p, ?_, rfl⟩, hv⟩
      exact ⟨∅, finite_empty, v, v.continuous.continuousOn, fun _ _ => rfl⟩
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (algebra p) hs
  rw [dense_iff_closure_eq]
  change closure (algebra p : Set C(Q, ℂ)) = univ
  rw [← StarSubalgebra.topologicalClosure_coe, ht]
  rfl

lemma completion [T4Space X] [CompactSpace Q] [T2Space Q]
    (p : C(Q, X)) (hp : Function.Surjective p)
    (hd : ∀ s : Set X, s.Finite → Dense (p ⁻¹' sᶜ))
    (c : ∀ a : X, C(Q, StoneCech (Punct a)))
    (hc : ∀ a z (hz : p z ≠ a), c a z = stoneCechUnit (⟨p z, hz⟩ : Punct a))
    (hsep : ∀ z w, p z = p w → c (p z) z = c (p z) w → z = w) :
    RealizesCompletion p := by
  refine ⟨?_, ?_, dense_algebra p c hc hsep, ⟨WeakDual.CharacterSpace.homeoEval Q ℂ⟩⟩
  · rintro s hs f hf ⟨R, hb⟩
    obtain ⟨u, hu⟩ := lift_finite p c hc s hs f hf R hb
    refine ⟨u, hu, fun v hv => ?_⟩
    have hh : p ⁻¹' sᶜ ⊆ {z | v z = u z} :=
      fun z hz => (hv z hz).trans (hu z hz).symm
    exact ContinuousMap.ext fun z =>
      closure_minimal hh (isClosed_eq v.continuous u.continuous) (hd s hs z)
  · intro s hs f u hu R hr
    rw [u.norm_le hr]
    constructor
    · intro hd' x hx
      obtain ⟨z, rfl⟩ := hp x
      rw [← hu z hx]
      exact hd' z
    · intro h
      have hh : p ⁻¹' sᶜ ⊆ {z | ‖u z‖ ≤ R} := by
        intro z hz
        change ‖u z‖ ≤ R
        rw [hu z hz]
        exact h _ hz
      exact fun z => closure_minimal hh
        (isClosed_le u.continuous.norm continuous_const) (hd s hs z)

end Mo92320

open Mo92320

theorem OMA.solution : type_of% @OMA.S_mo_92320.main := by
  intro X Y _ _ _ _ _ _ h hh
  refine ⟨necessity h hh, ?_⟩
  intro hd
  have hex (x : X) : ∃ u : C(Y, StoneCech (Punct x)), ∀ y, project x (u y) = h y := by
    obtain ⟨g, hg, he⟩ := CompactT2.ExtremallyDisconnected.projective h.continuous
      (project x).continuous (project_surj x (hd x))
    exact ⟨⟨g, hg⟩, congrFun he⟩
  choose l hl using hex
  let encode : Y → X × (∀ x : X, StoneCech (Punct x)) := fun y => (h y, fun x => l x y)
  have he : Continuous encode := h.continuous.prodMk (continuous_pi fun x => (l x).continuous)
  let Q := ↥(range encode)
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp (isCompact_range he)
  let q : C(Y, Q) := ⟨_, he.rangeFactorization⟩
  let p : C(Q, X) := ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let c : ∀ x : X, C(Q, StoneCech (Punct x)) := fun x => ⟨fun z => z.val.2 x,
    (continuous_apply x).comp (continuous_snd.comp continuous_subtype_val)⟩
  have hc : ∀ a z (hz : p z ≠ a), c a z = stoneCechUnit (⟨p z, hz⟩ : Punct a) := by
    intro a z hz
    obtain ⟨y, rfl⟩ := (rangeFactorization_surjective (f := encode)) z
    exact unique_lift _ _ (hl a y)
  have sep : ∀ z w, p z = p w → c (p z) z = c (p z) w → z = w := by
    intro z w hz hzw
    apply Subtype.ext
    apply Prod.ext hz
    funext a
    by_cases ha : p z = a
    · subst a
      exact hzw
    · have ha' : p w ≠ a := hz ▸ ha
      change c a z = c a w
      rw [hc _ _ ha, hc _ _ ha']
      exact congrArg stoneCechUnit (Subtype.ext hz)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨y, rfl⟩ := hh.1 x
    exact ⟨q y, rfl⟩
  have hd' : ∀ s : Set X, s.Finite → Dense (p ⁻¹' sᶜ) := by
    intro s hs
    have hpre := preimage_dense h hh (finite_dense hd s hs)
    rw [dense_iff_inter_open]
    intro U hu hne
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy⟩ := (rangeFactorization_surjective (f := encode)) z
    obtain ⟨v, hv, hw⟩ := hpre.inter_open_nonempty (q ⁻¹' U) (hu.preimage q.continuous)
      ⟨y, show q y ∈ U from (show q y = z from hy).symm ▸ hz⟩
    exact ⟨q v, hv, hw⟩
  refine ⟨l, hl, Q, inferInstance, inferInstance, inferInstance, q, p,
    rangeFactorization_surjective, fun _ => rfl, ?_, completion p hp hd' c hc sep⟩
  intro y z
  constructor
  · intro hyz
    exact ⟨congrArg p hyz, congrArg (c (h y)) hyz⟩
  · exact fun hz => sep (q y) (q z) hz.1 hz.2
