import OMAReductions.R_wp_furstenberg_R1_H2_R1

-- Credit: @MMexicann

open MeasureTheory Set Function Filter OMA.S_wp_furstenberg
open scoped ENNReal

namespace OMA.R_wp_furstenberg_R1_H2_R1_H2_R1

-- A rectangular return lattice with full tower mass.
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ (C : Set Circle1) (m n : ℕ), MeasurableSet C → 1 < m → 1 < n →
    (m : ℝ≥0∞) * n * μ C = 1 →
    (∀ i j : ℕ, C ∩ ((mulBy 2)^[i] ∘ (mulBy 3)^[j]) ⁻¹' C =
      if m ∣ i ∧ n ∣ j then C else ∅) → False

-- An independent product of two nonconstant binary processes with a diffuse marginal.
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    ∀ f g : Circle1 → ℕ → Bool, Measurable f → Measurable g →
    (∀ x i, f (mulBy 2 x) i = f x (i+1)) → (∀ x, f (mulBy 3 x) = f x) →
    (∀ x i, g (mulBy 3 x) i = g x (i+1)) → (∀ x, g (mulBy 2 x) = g x) →
    Ergodic (fun (a : ℕ → Bool) i => a (i+1)) (μ.map f) →
    Ergodic (fun (a : ℕ → Bool) i => a (i+1)) (μ.map g) →
    (∀ a, μ.map f {a} ≠ 1) → (∀ b, μ.map g {b} ≠ 1) →
    μ.map (fun x => (f x, g x)) = (μ.map f).prod (μ.map g) →
    ((∀ a, μ.map f {a} = 0) ∨ (∀ b, μ.map g {b} = 0)) → False

section General

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} [IsProbabilityMeasure μ] {T S : X → X}

-- Record visits under T to a nontrivial S-invariant set.
lemma binary_factor (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hTS : Function.Commute T S)
    (hj : ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → S ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) (hn : ¬ Ergodic S μ) :
    ∃ f : X → ℕ → Bool, Measurable f ∧
      Semiconj f T (fun (a : ℕ → Bool) i => a (i+1)) ∧
      (∀ x, f (S x) = f x) ∧
      Ergodic (fun (a : ℕ → Bool) i => a (i+1)) (μ.map f) ∧
      ∀ a, μ.map f {a} ≠ 1 := by
  classical
  obtain ⟨A,hA,hSA,hpos,hneg⟩ :
      ∃ A : Set X, MeasurableSet A ∧ S ⁻¹' A = A ∧ μ A ≠ 0 ∧ μ Aᶜ ≠ 0 := by
    by_contra! h
    apply hn
    refine Ergodic.of_preimage_eq hS ?_
    intro A hA he
    have hh : μ A = 0 ∨ μ Aᶜ = 0 := or_iff_not_imp_left.mpr (h A hA he)
    simpa [eventuallyEmptyOrUniv_iff, ae_iff, and_comm, or_comm] using! hh
  let f : X → ℕ → Bool := fun x i => decide (T^[i] x ∈ A)
  let σ : (ℕ → Bool) → ℕ → Bool := fun a i => a (i+1)
  have hf : Measurable f := by
    refine measurable_pi_iff.mpr fun i => measurable_to_bool ?_
    simpa only [preimage, mem_singleton_iff, f, Bool.decide_iff, ofPred_mem_eq] using
      hA.preimage (hT.iterate i).measurable
  have hσ : Measurable σ := measurable_pi_iff.mpr fun i => measurable_pi_apply (i+1)
  have hft : Semiconj f T σ := by
    intro x
    funext i
    rfl
  have hfs : ∀ x, f (S x) = f x := by
    intro x
    funext i
    have hh : S (T^[i] x) ∈ A ↔ T^[i] x ∈ A := Set.ext_iff.mp hSA _
    rw [Bool.eq_iff_iff]
    simp only [f, Bool.decide_iff, hTS.iterate_left i x, hh]
  have hmp : MeasurePreserving f μ (μ.map f) := ⟨hf, rfl⟩
  refine ⟨f, hf, hft, hfs, ?_, ?_⟩
  · refine Ergodic.of_preimage_eq (hmp.of_semiconj hT hft hσ) ?_
    intro B hB hb
    have ht : T ⁻¹' (f ⁻¹' B) = f ⁻¹' B := by
      rw [← preimage_comp, hft.comp_eq, preimage_comp, hb]
    have hs : S ⁻¹' (f ⁻¹' B) = f ⁻¹' B := by
      ext x
      simp only [mem_preimage, hfs]
    have hh : μ.map f B = 0 ∨ μ.map f Bᶜ = 0 := by
      rw [Measure.map_apply hf hB, Measure.map_apply hf hB.compl, preimage_compl]
      exact hj _ (hB.preimage hf) ht hs
    simpa [eventuallyEmptyOrUniv_iff, ae_iff, and_comm, or_comm] using! hh
  · intro a ha
    have he := (prob_compl_eq_zero_iff (measurableSet_singleton a)).mpr ha
    rw [Measure.map_apply hf (measurableSet_singleton a).compl] at he
    cases hv : a 0 with
    | false =>
      apply hpos
      refine measure_mono_null (t := f ⁻¹' {a}ᶜ) ?_ he
      intro x hx hxa
      have hh := congrFun (show f x = a from hxa) 0
      simp [f, hx, hv] at hh
    | true =>
      apply hneg
      refine measure_mono_null (t := f ⁻¹' {a}ᶜ) ?_ he
      intro x hx hxa
      have hh := congrFun (show f x = a from hxa) 0
      simp [f, show x ∉ A from hx, hv] at hh

-- For every g-event, the law of f restricted to that event is still invariant.
-- Ergodicity of the f-law forces this dominated law to be a scalar multiple.
lemma independent_factors {f : X → Y} {g : X → Z} {σ : Y → Y}
    (hT : MeasurePreserving T μ μ) (hf : Measurable f) (hg : Measurable g)
    (hft : Semiconj f T σ) (hgt : ∀ x, g (T x) = g x)
    (he : Ergodic σ (μ.map f)) :
    μ.map (fun x => (f x, g x)) = (μ.map f).prod (μ.map g) := by
  symm
  refine Measure.prod_eq ?_
  intro A B hA hB
  have hD := hB.preimage hg
  have hfix : T ⁻¹' (g ⁻¹' B) = g ⁻¹' B := by
    ext x
    simp only [mem_preimage, hgt]
  have hres := hT.restrict_preimage hD
  rw [hfix] at hres
  have hp : MeasurePreserving f (μ.restrict (g ⁻¹' B)) ((μ.restrict (g ⁻¹' B)).map f) :=
    ⟨hf, rfl⟩
  obtain ⟨c, hc⟩ := he.eq_smul_of_absolutelyContinuous
    (hp.of_semiconj hres hft he.measurable)
    (Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hf))
  have hc' : μ.map g B = c := by
    have h := DFunLike.congr_fun hc univ
    simpa [Measure.map_apply hf, Measure.map_apply hg hB] using h
  rw [Measure.map_apply (hf.prodMk hg) (hA.prod hB)]
  change μ ((f ⁻¹' A) ∩ (g ⁻¹' B)) = _
  rw [← Measure.restrict_apply (hA.preimage hf), ← Measure.map_apply hf hA, hc,
    smul_apply, smul_eq_mul, hc', mul_comm]

-- The first-return tower of an atom in an ergodic probability system is full.
lemma atom_mass [MeasurableSingletonClass X] (hT : Ergodic T μ)
    (x : X) (hx : μ {x} ≠ 0) (hn : μ {x} ≠ 1) :
    1 < minimalPeriod T x ∧ (minimalPeriod T x : ℝ≥0∞) * μ {x} = 1 := by
  let m := minimalPeriod T x
  have hs := measurableSet_singleton x
  obtain ⟨y,hy,k,hk,hky⟩ :=
    hT.toMeasurePreserving.exists_mem_iterate_mem hs.nullMeasurableSet hx
  have hyx : y = x := hy
  subst y
  have hp : IsPeriodicPt T k x := hky
  have hm : 0 < m := hp.minimalPeriod_pos (Nat.pos_of_ne_zero hk)
  let D : ℕ → Set X := fun i => T^[i] ⁻¹' {x}
  let U := ⋃ i ∈ Finset.range m, D i
  have hd : ∀ i, MeasurableSet (D i) := fun i =>
    hs.preimage (hT.toMeasurePreserving.iterate i).measurable
  have hv : ∀ i, μ (D i) = μ {x} := fun i =>
    (hT.toMeasurePreserving.iterate i).measure_preimage hs.nullMeasurableSet
  have hdis : ∀ i j : ℕ, i < j → j < m → Disjoint (D i) (D j) := by
    intro i j hij hj
    refine Set.disjoint_left.mpr ?_
    intro z hi hjz
    have hi' : T^[i] z = x := hi
    have hj' : T^[j] z = x := hjz
    have hret : IsPeriodicPt T (j-i) x := by
      change T^[j-i] x = x
      calc
        T^[j-i] x = T^[j-i] (T^[i] z) := by rw [hi']
        _ = T^[j] z := by rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
        _ = x := hj'
    exact (not_lt_of_ge (hret.minimalPeriod_le (Nat.sub_pos_of_lt hij)))
      ((Nat.sub_le _ _).trans_lt hj)
  have hpair : Set.PairwiseDisjoint (↑(Finset.range m)) D := by
    intro i hi j hj hij
    rcases hij.lt_or_gt with h|h
    · exact hdis i j h (Finset.mem_range.mp hj)
    · exact (hdis j i h (Finset.mem_range.mp hi)).symm
  have hu : MeasurableSet U := MeasurableSet.biUnion (Finset.countable_toSet (Finset.range m))
    (fun i _ => hd i)
  have hsub : {x} ⊆ U := subset_iUnion₂_of_subset 0 (Finset.mem_range.mpr hm) Subset.rfl
  have hforward : U ⊆ T ⁻¹' U := by
    intro z hz
    obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp hz
    change T z ∈ U
    cases i with
    | zero =>
      have hzx : z = x := hiz
      subst z
      refine mem_iUnion₂.mpr ⟨m-1, Finset.mem_range.mpr (by omega), ?_⟩
      change T^[m-1] (T x) = x
      rw [← iterate_succ_apply, show (m-1).succ = m by omega]
      exact iterate_minimalPeriod
    | succ i =>
      refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_trans (Nat.lt_succ_self i) (Finset.mem_range.mp hi)), ?_⟩
      change T^[i] (T z) = x
      rw [← iterate_succ_apply]
      exact hiz
  have hae : U =ᵐ[μ] T ⁻¹' U :=
    ae_eq_of_subset_of_measure_ge hforward
      (hT.toMeasurePreserving.measure_preimage hu.nullMeasurableSet).le
      hu.nullMeasurableSet (measure_ne_top _ _)
  have hfull := (hT.toPreErgodic.prob_eq_zero_or_one hu.nullMeasurableSet hae.symm).resolve_left
    (fun h => hx (measure_mono_null hsub h))
  have he : (m : ℝ≥0∞) * μ {x} = 1 := by
    unfold U at hfull
    rw [measure_biUnion_finset hpair (fun i _ => hd i)] at hfull
    simpa [hv, nsmul_eq_mul] using hfull
  refine ⟨?_, he⟩
  change 1 < m
  by_contra! h
  have ho : m = 1 := by omega
  exact hn (by simpa [ho] using he)

end General

theorem main : H1 → H2 → OMA.R_wp_furstenberg_R1_H2_R1.H2 := by
  intro hp hd μ hμ h2 h3 hj hn2 hn3 ha hs
  have hc : Function.Commute (mulBy 2) (mulBy 3) := by
    intro x
    exact smul_comm (2 : ℕ) (3 : ℕ) x
  obtain ⟨f,hf,hft,hfs,hfe,hfn⟩ := binary_factor h2 h3 hc hj hn3
  obtain ⟨g,hg,hgs,hgt,hge,hgn⟩ :=
    binary_factor h3 h2 hc.symm (fun A hA hB hC => hj A hA hC hB) hn2
  have hi := independent_factors h2 hf hg hft hgt hfe
  by_cases hdif : (∀ a, μ.map f {a} = 0) ∨ (∀ b, μ.map g {b} = 0)
  · exact hd μ hμ h2 h3 hj ha hs f g hf hg (fun x i => congrFun (hft x) i) hfs
      (fun x i => congrFun (hgs x) i) hgt hfe hge hfn hgn hi hdif
  push Not at hdif
  obtain ⟨⟨a,ha0⟩,b,hb0⟩ := hdif
  obtain ⟨hm,hma⟩ := atom_mass hfe a ha0 (hfn a)
  obtain ⟨hn,hnb⟩ := atom_mass hge b hb0 (hgn b)
  let σ : (ℕ → Bool) → ℕ → Bool := fun u i => u (i+1)
  let C := (f ⁻¹' {a}) ∩ (g ⁻¹' {b})
  have hC : MeasurableSet C :=
    ((measurableSet_singleton a).preimage hf).inter ((measurableSet_singleton b).preimage hg)
  have he : μ C = μ.map f {a} * μ.map g {b} := by
    have hh := DFunLike.congr_fun hi ({a} ×ˢ {b})
    rw [Measure.map_apply (hf.prodMk hg) ((measurableSet_singleton a).prod
      (measurableSet_singleton b)), Measure.prod_prod] at hh
    exact hh
  refine hp μ hμ h2 h3 hj ha hs C _ _ hC hm hn ?_ ?_
  · rw [he, mul_mul_mul_comm, hma, hnb, one_mul]
  · intro i j
    have hf3 : ∀ x, f ((mulBy 3)^[j] x) = f x := by
      intro x
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', hfs, ih]
    have hg2 : ∀ x, g ((mulBy 2)^[i] x) = g x := by
      intro x
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', hgt, ih]
    ext x
    have hret (hx : x ∈ C) :
        ((mulBy 2)^[i] ∘ (mulBy 3)^[j]) x ∈ C ↔
          minimalPeriod σ a ∣ i ∧ minimalPeriod σ b ∣ j := by
      have hxa : f x = a := hx.1
      have hxb : g x = b := hx.2
      change f ((mulBy 2)^[i] ((mulBy 3)^[j] x)) = a ∧
        g ((mulBy 2)^[i] ((mulBy 3)^[j] x)) = b ↔ _
      rw [hft.iterate_right i _, hf3, hg2, hgs.iterate_right j _, hxa, hxb]
      exact and_congr isPeriodicPt_iff_minimalPeriod_dvd isPeriodicPt_iff_minimalPeriod_dvd
    split_ifs with h
    · exact ⟨fun hx => hx.1, fun hx => ⟨hx, (hret hx).mpr h⟩⟩
    · exact ⟨fun hx => (h ((hret hx.1).mp hx.2)).elim, fun hx => (notMem_empty x hx).elim⟩

end OMA.R_wp_furstenberg_R1_H2_R1_H2_R1
