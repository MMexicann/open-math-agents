import OMAStatements.S_mo_321481

/-!
# The free σ-algebra Stone space, its fibres, and integration
Source: https://mathoverflow.net/questions/321481
Credit: @MMexicann
-/

open Set Function MeasureTheory Filter Topology
open scoped CompactlySupported

namespace OMA.S_mo_321481

variable {I : Type}
local instance (priority := high) (I : Type) : MeasurableSpace (Y I) := stoneBorel I
local instance (I : Type) : BorelSpace (Y I) := ⟨rfl⟩
local instance (I : Type) : CompactSpace (Y I) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem dense : DenseRange (e (I := I)) := by
  intro y
  rw [closure_subtype, ← range_comp]
  exact y.property

theorem cont : Continuous (project (I := I)) :=
  continuous_pi fun i => (continuous_apply (coord i)).comp continuous_subtype_val

@[simp] theorem section_eq (x : X I) : project (e x) = x := by
  funext i
  simp [project, e, test, coord]

def hat (a : Event I) : Set (Y I) := {y | y.val a = true}

theorem clopen (a : Event I) : IsClopen (hat a) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply a).comp continuous_subtype_val)

@[simp] theorem pre (a : Event I) : e ⁻¹' hat a = a.val := by
  ext x
  simp [e, test, hat]

@[simp] theorem mem (a : Event I) (x : X I) : e x ∈ hat a ↔ x ∈ a.val :=
  Set.ext_iff.mp (pre a) x

theorem separate (y z : Y I) (h : y ≠ z) :
    ∃ a : Event I, ¬ (y ∈ hat a ↔ z ∈ hat a) := by
  by_contra! h'
  apply h
  apply Subtype.ext
  funext a
  have ha := h' a
  simp only [hat, mem_ofPred_eq] at ha
  cases h₁ : y.val a <;> cases h₂ : z.val a <;> simp_all

-- Split every fibre using a countable block. Its exact match event is
-- measurable, yet a sequence changing just one bit escapes this event.
theorem extra [Infinite I] (x : X I) : ∃ y : Y I, project y = x ∧ y ≠ e x := by
  classical
  let j := Infinite.natEmbedding I
  let a : Event I := ⟨⋂ n : ℕ, {z : X I | z (j n) = x (j n)},
    MeasurableSet.iInter fun n => (measurable_pi_apply (X := fun _ : I => Bool) (j n)) (measurableSet_singleton _)⟩
  let u (n : ℕ) (i : I) := if i = j n then !(x i) else x i
  have hlim : Tendsto u atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hi : ∀ᶠ n in atTop, i ≠ j n := by
      by_cases h : i ∈ range j
      · obtain ⟨m, rfl⟩ := h
        exact (eventually_gt_atTop m).mono fun n hn => fun he =>
          hn.ne (j.injective he)
      · exact Eventually.of_forall fun n he => h ⟨n, he.symm⟩
    exact tendsto_const_nhds.congr' (hi.mono fun n hn => (ite_eq_right hn).symm)
  have hc : IsClosed (project '' (hat a)ᶜ) :=
    ((clopen a).isOpen.isClosed_compl.isCompact.image cont).isClosed
  have hx : x ∈ project '' (hat a)ᶜ := by
    apply hc.mem_of_tendsto hlim
    refine Eventually.of_forall fun n => ⟨e (u n), ?_, section_eq _⟩
    rw [mem_compl_iff, mem]
    intro h
    have hh := mem_iInter.mp h n
    simp [u] at hh
  obtain ⟨y, hy, he⟩ := hx
  refine ⟨y, he, ?_⟩
  rintro rfl
  exact hy ((mem a x).mpr (mem_iInter.mpr fun _ => rfl))

theorem discontinuous [Infinite I] (x : X I) : ¬ ContinuousAt e x := by
  intro h
  obtain ⟨y, hp, hn⟩ := extra x
  have ht : Tendsto project (𝓝 y) (𝓝 x) := hp ▸ cont.continuousAt
  have hid : Tendsto id (𝓝[range e] y) (𝓝 y) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have he : (id : Y I → Y I) =ᶠ[𝓝[range e] y] e ∘ project := by
    refine eventuallyEq_of_mem self_mem_nhdsWithin ?_
    rintro _ ⟨z, rfl⟩
    simp
  have hne : NeBot (𝓝[range e] y) := mem_closure_iff_nhdsWithin_neBot.mp (dense y)
  exact hn (tendsto_nhds_unique (hid.congr' he)
    ((h.tendsto.comp ht).mono_left nhdsWithin_le_nhds))
-- Only scalar compositions with the section need to be measurable. This
-- avoids confusing the product σ-algebra with the Borel σ-algebra of Y.
noncomputable def baireAlg (I : Type) : Subalgebra ℝ C(Y I, ℝ) where
  carrier := {f | Measurable fun x => f (e x)}
  algebraMap_mem' _ := measurable_const
  add_mem' ha hb := Measurable.add ha hb
  mul_mem' ha hb := Measurable.mul ha hb

noncomputable def charFun {t : Set (Y I)} (ht : IsClopen t) : C(Y I, ℝ) :=
  ⟨t.indicator (fun _ => 1), ht.continuous_indicator continuous_const⟩

theorem char_pre {t : Set (Y I)} (ht : IsClopen t) {x : X I} :
    charFun ht (e x) = 1 ↔ x ∈ e ⁻¹' t := by
  by_cases hx : e x ∈ t <;> simp [charFun, hx]

theorem meas (f : C(Y I, ℝ)) : Measurable fun x => f (e x) := by
  classical
  have hsep : (baireAlg I).SeparatesPoints := by
    intro y z h
    obtain ⟨a, ha⟩ := separate y z h
    refine ⟨charFun (clopen a), ?_, ?_⟩
    · refine ⟨charFun (clopen a), ?_, rfl⟩
      change Measurable fun x : X I => (hat a).indicator (fun _ => (1:ℝ)) (e x)
      have he : (fun x : X I => (hat a).indicator (fun _ => (1:ℝ)) (e x)) =
          a.val.indicator (fun _ => (1:ℝ)) := by
        funext x
        by_cases hx : x ∈ a.val <;> simp [hx]
      rw [he]
      exact measurable_const.indicator a.property
    · by_cases hy : y ∈ hat a <;> by_cases hz : z ∈ hat a <;>
        simp_all [charFun]
  have hc : IsClosed (baireAlg I : Set C(Y I, ℝ)) := by
    apply isSeqClosed_iff_isClosed.mp
    intro u v hu hv
    change Measurable fun x => v (e x)
    refine measurable_of_tendsto_metrizable
      (f := fun n x => u n (e x)) hu (tendsto_pi_nhds.mpr fun x => ?_)
    exact (continuous_eval_const (e x)).continuousAt.tendsto.comp hv
  have ht := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (baireAlg I) hsep
  have hf : f ∈ (baireAlg I).topologicalClosure := by rw [ht]; trivial
  exact hc.closure_subset hf

theorem clopen_meas {t : Set (Y I)} (ht : IsClopen t) :
    MeasurableSet (e ⁻¹' t) := by
  have h := meas (charFun ht) (measurableSet_singleton (1 : ℝ))
  have he : (fun x => charFun ht (e x)) ⁻¹' {1} = e ⁻¹' t :=
    Set.ext fun _ => char_pre ht
  rwa [he] at h

theorem correspondence (s : Set (X I)) : MeasurableSet s ↔
    ∃! t : Set (Y I), IsClopen t ∧ e ⁻¹' t = s := by
  constructor
  · intro hs
    let a : Event I := ⟨s, hs⟩
    refine ⟨hat a, ⟨clopen a, pre a⟩, ?_⟩
    rintro t ⟨ht, he⟩
    have hc : IsClosed {y : Y I | y ∈ t ↔ y ∈ hat a} := by
      convert (ht.inter (clopen a)).union (ht.compl.inter (clopen a).compl) |>.isClosed using 1
      ext y
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    apply Set.ext
    apply fun y => show y ∈ t ↔ y ∈ hat a from ?_
    apply hc.closure_subset_iff.mpr _ (dense y)
    rintro _ ⟨x, rfl⟩
    exact (Set.ext_iff.mp he x).trans (mem a x).symm
  · rintro ⟨t, ⟨ht, rfl⟩, _⟩
    exact clopen_meas ht
-- Close the graph in a compact product. A measurable cut at any real
-- threshold lifts to a clopen, forcing the closed graph to be single-valued.
theorem extend (g : X I → ℝ) (hg : Measurable g) (c : ℝ) (hb : ∀ x, ‖g x‖ ≤ c) :
    ∃ f : C(Y I, ℝ), ∀ x, f (e x) = g x := by
  let B := ↥(Metric.closedBall (0:ℝ) c)
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℝ) c)
  let h (x : X I) : B := ⟨g x, by simpa [Metric.mem_closedBall] using hb x⟩
  let G := closure (range fun x => (e x, h x))
  let p : G → Y I := fun z => z.val.1
  let q : G → ℝ := fun z => z.val.2.val
  let d (x : X I) : G := ⟨(e x, h x), subset_closure (mem_range_self _)⟩
  have hd : DenseRange d := by
    intro z
    rw [closure_subtype, ← range_comp]
    exact z.property
  have hp : Continuous p := continuous_subtype_val.fst
  have hq : Continuous q := continuous_subtype_val.comp continuous_subtype_val.snd
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have hsurj : Surjective p := by
    intro y
    have hc := (isCompact_range hp).isClosed
    exact closure_minimal (s := range e) (by rintro _ ⟨x, rfl⟩; exact ⟨d x, rfl⟩) hc (dense y)
  have hle (z w : G) (hpw : p z = p w) : q z ≤ q w := by
    by_contra! hlt
    let r := (q z + q w) / 2
    let a : Event I := ⟨{x | g x ≤ r}, measurableSet_le hg measurable_const⟩
    have hc : IsClosed {v : G | (p v ∈ hat a ∧ q v ≤ r) ∨ (p v ∉ hat a ∧ r ≤ q v)} :=
      (((clopen a).isClosed.preimage hp).inter (isClosed_le hq continuous_const)).union
        (((clopen a).compl.isClosed.preimage hp).inter (isClosed_le continuous_const hq))
    have hr : range d ⊆ {v : G | (p v ∈ hat a ∧ q v ≤ r) ∨ (p v ∉ hat a ∧ r ≤ q v)} := by
      rintro _ ⟨x, rfl⟩
      change (e x ∈ hat a ∧ g x ≤ r) ∨ (e x ∉ hat a ∧ r ≤ g x)
      rw [mem]
      exact (le_or_gt (g x) r).imp (fun h => ⟨h,h⟩) (fun h => ⟨h.not_ge,h.le⟩)
    rcases closure_minimal hr hc (hd z) with ⟨_, hz⟩ | ⟨hz, _⟩
    · dsimp [r] at hz
      linarith
    rcases closure_minimal hr hc (hd w) with ⟨hw, _⟩ | ⟨_, hw⟩
    · exact hz (hpw.symm ▸ hw)
    · dsimp [r] at hw
      linarith
  have hinj : Injective p := fun z w he =>
    Subtype.ext (Prod.ext he (Subtype.ext (le_antisymm (hle z w he) (hle w z he.symm))))
  let P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨hinj, hsurj⟩) hp
  refine ⟨⟨q ∘ P.symm, hq.comp P.symm.continuous⟩, fun x => ?_⟩
  change q (P.symm (P (d x))) = _
  rw [P.symm_apply_apply]

theorem scalar (g : X I → ℝ) :
    (Measurable g ∧ ∃ c : ℝ, ∀ x, ‖g x‖ ≤ c) ↔
      ∃! f : C(Y I, ℝ), ∀ x, f (e x) = g x := by
  constructor
  · rintro ⟨hg, c, hb⟩
    obtain ⟨f, hf⟩ := extend g hg c hb
    refine ⟨f, hf, fun k hk => ContinuousMap.ext fun y => ?_⟩
    exact congrFun (dense.equalizer k.continuous f.continuous
      (funext fun x => (hk x).trans (hf x).symm)) y
  · rintro ⟨f, hf, _⟩
    have he : g = fun x => f (e x) := (funext hf).symm
    rw [he]
    exact ⟨meas f, ‖f‖, fun x => f.norm_coe_le_norm (e x)⟩

-- The integral is defined on scalar pullbacks. No Borel measurability
-- assumption on the section as a Y-valued map is needed.
theorem integral_repr (μ : Measure (X I)) [IsFiniteMeasure μ] :
    ∃! ν : Measure (Y I), represents μ ν := by
  have hi (f : C_c(Y I, ℝ)) : Integrable (fun x => f (e x)) μ := by
    refine (integrable_const ‖f.toContinuousMap‖).mono'
      (meas f.toContinuousMap).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => f.toContinuousMap.norm_coe_le_norm (e x)
  let L : C_c(Y I, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f => ∫ x, f (e x) ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_smul c (fun x => f (e x)) }
    (fun f hf => integral_nonneg (fun x => hf (e x)))
  let ν := RealRMK.rieszMeasure L
  have hr (f : C(Y I, ℝ)) : ∫ y, f y ∂ν = ∫ x, f (e x) ∂μ :=
    RealRMK.integral_rieszMeasure L ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨ν, ⟨inferInstance, inferInstance, hr⟩, ?_⟩
  rintro ρ ⟨_, hreg, hρ⟩
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    (hρ f.toContinuousMap).trans (hr f.toContinuousMap).symm

variable {μ : Measure (X I)} {ν : Measure (Y I)}

theorem clopen_value [IsFiniteMeasure μ] (h : represents μ ν)
    {t : Set (Y I)} (ht : IsClopen t) : ν t = μ (e ⁻¹' t) := by
  have := h.1
  have he : (fun x => charFun ht (e x)) =
      (e ⁻¹' t).indicator (1 : X I → ℝ) := by
    funext x
    by_cases hx : e x ∈ t <;> simp [charFun, hx]
  have hi := h.2.2 (charFun ht)
  rw [he] at hi
  change (∫ y, t.indicator 1 y ∂ν) = _ at hi
  rw [integral_indicator_one ht.isOpen.measurableSet,
    integral_indicator_one (clopen_meas ht)] at hi
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hi
theorem mproject : Measurable (project (I := I)) :=
  measurable_pi_iff.mpr fun i => ((continuous_apply i).comp cont).measurable

-- First restrict to any clopen of Y, then project. This is stronger than
-- agreement after projecting the whole measure, which need not see the
-- distinction between different points of a fibre.
theorem restrict_project [IsFiniteMeasure μ] (h : represents μ ν)
    {t : Set (Y I)} (ht : IsClopen t) :
    Measure.map project (ν.restrict t) = μ.restrict (e ⁻¹' t) := by
  have hν := h.1
  let C := {s : Set (X I) | MeasurableSet s ∧ IsClopen s}
  have hgen : (inferInstance : MeasurableSpace (X I)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
    refine iSup_le fun i => ?_
    rintro _ ⟨s, hs, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨(measurable_pi_apply (X := fun _ : I => Bool) i) hs,
        (isClopen_discrete s).preimage (continuous_apply i)⟩
  have hpi : IsPiSystem C := fun _ ha _ hb _ =>
    ⟨ha.1.inter hb.1, ha.2.inter hb.2⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen hpi
    (eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0, mem_univ _⟩)
    (fun _ => ⟨MeasurableSet.univ, isClopen_univ⟩) (fun _ => measure_ne_top _ _) ?_
  rintro s ⟨hs, hc⟩
  rw [Measure.map_apply mproject hs, Measure.restrict_apply (hs.preimage mproject),
      Measure.restrict_apply hs, clopen_value h ((hc.preimage cont).inter ht), preimage_inter]
  have he : e ⁻¹' (project ⁻¹' s) = s := by ext; simp
  rw [he]

theorem null_piece [IsFiniteMeasure μ] (h : represents μ ν) (x : X I)
    {t : Set (Y I)} (ht : IsClopen t) (hx : e x ∉ t) :
    ν ({y | project y = x} ∩ t) = 0 := by
  let s := (e ⁻¹' t)ᶜ
  have hs : MeasurableSet s := (clopen_meas ht).compl
  have hz : (Measure.map project (ν.restrict t)) s = 0 := by
    rw [restrict_project h ht, Measure.restrict_apply hs]
    simp [s]
  rw [Measure.map_apply mproject hs, Measure.restrict_apply (hs.preimage mproject)] at hz
  refine measure_mono_null ?_ hz
  intro y hy
  refine ⟨?_, hy.2⟩
  change e (project y) ∉ t
  rw [show project y = x from hy.1]
  exact hx

-- Regularity turns the potentially uncountable union of null fragments
-- into finite covers of compact subsets.
theorem fibre [IsFiniteMeasure μ] (h : represents μ ν) (x : X I) :
    ν {y | project y = x ∧ y ≠ e x} = 0 := by
  have hν := h.1
  have hreg := h.2.1
  have hm : MeasurableSet {y | project y = x ∧ y ≠ e x} :=
    (isClosed_eq cont continuous_const).measurableSet.inter
      (measurableSet_singleton (e x)).compl
  rw [hm.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ν _)]
  apply le_antisymm _ bot_le
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
  let D := {t : Set (Y I) // IsClopen t ∧ e x ∉ t}
  have hcover : K ⊆ ⋃ d : D, d.val := by
    intro y hy
    obtain ⟨a, ha⟩ := separate y (e x) (hK hy).2
    by_cases hz : e x ∈ hat a
    · exact mem_iUnion.mpr ⟨⟨(hat a)ᶜ, (clopen a).compl, fun h => h hz⟩, fun h =>
        ha (iff_of_true h hz)⟩
    · exact mem_iUnion.mpr ⟨⟨hat a, clopen a, hz⟩, by
        by_contra hn
        exact ha (iff_of_false hn hz)⟩
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover (fun d : D => d.val)
    (fun d => d.property.1.isOpen) hcover
  have hz : ν (⋃ d : ↥F, {y | project y = x} ∩ d.val.val) = 0 :=
    measure_iUnion_null fun d => null_piece h x d.val.property.1 d.val.property.2
  suffices ν K = 0 from this.le
  refine measure_mono_null (fun y hy => ?_) hz
  obtain ⟨d, hd, hy'⟩ := mem_iUnion₂.mp (hF hy)
  exact mem_iUnion.mpr ⟨⟨d, hd⟩, (hK hy).1, hy'⟩

end OMA.S_mo_321481

open OMA.S_mo_321481

theorem OMA.solution : type_of% @OMA.S_mo_321481.main := by
  intro I hI
  refine ⟨?_, inferInstance, inferInstance, correspondence, dense, cont, section_eq, extra, discontinuous,
    scalar, fun μ _ => integral_repr μ, fun μ ν _ h => fibre h⟩
  exact isCompact_iff_compactSpace.mp isClosed_closure.isCompact
