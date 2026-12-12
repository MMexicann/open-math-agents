import OMAStatements.S_mo_449400
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
For the variational equation strategy see the comments on MathOverflow 449400.
Compare Frisch, Podvigina, Villone and Zheligovsky, arXiv:1111.2516 §II, on
commutation of the derivatives of the flow maps. Here the criterion concerns
the derivatives of the generator itself. We need no assumptions on multiplicities
of eigenvalues.
-/

open Set Filter OMA.S_mo_449400
open scoped ContDiff Topology InnerProductSpace

namespace Flow449400

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma conservative_iff [CompleteSpace E] {f : E → E} (hf : Differentiable ℝ f) :
    Conservative f ↔ ∀ x, IsSelfAdjoint (fderiv ℝ f x) := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hd (x) : HasFDerivAt (fun z => L (f z)) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x (hf x).hasFDerivAt
  constructor
  · rintro ⟨V, hV⟩ x
    have H (z) : HasFDerivAt V (L (f z)) z := hasGradientAt_iff_hasFDerivAt.mp (hV z)
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr ?_ |>.symm
    intro u v
    rw [real_inner_comm _ u]
    exact second_derivative_symmetric_of_eventually (Eventually.of_forall H) (hd x) u v
  · intro h
    obtain ⟨V, hV⟩ := (convex_univ (𝕜 := ℝ) (E := E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_univ ((show Differentiable ℝ (fun z => L (f z)) from fun x =>
        (hd x).differentiableAt).differentiableOn) (by
        intro x _ u v
        rw [(hd x).fderiv]
        change ⟪fderiv ℝ f x u, v⟫_ℝ = ⟪fderiv ℝ f x v, u⟫_ℝ
        rw [real_inner_comm u]
        exact (ContinuousLinearMap.eq_adjoint_iff _ _).mp (h x).star_eq.symm u v)
    exact ⟨V, fun x => hasGradientAt_iff_hasFDerivAt.mpr (hV x (mem_univ _))⟩

variable {F : E → E} {Y : ℝ → E → E}

lemma flow_add (H : Flow F Y) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : E) :
    Y (t + s) x = Y t (Y s x) := by
  apply (H.2.2 (Y s x)).2 (fun r => Y (r + s) x) _ ht
  refine ⟨by simp, ?_⟩
  intro r hr
  have hm : MapsTo (fun u => u + s) (Ici 0) (Ici 0) := fun _ h => add_nonneg h hs
  have hD := ((H.2.2 x).1.2 _ (add_nonneg hr hs)).scomp r
    ((hasDerivWithinAt_id r (Ici 0)).add_const s) hm
  simpa only [one_smul, Function.comp_def, id_eq] using hD

abbrev Strip (E : Type*) := (Ici (0 : ℝ)) ×ˢ (univ : Set E)

def D (Y : ℝ → E → E) := fderivWithin ℝ (Function.uncurry Y) (Strip E)

def J (Y : ℝ → E → E) (x : E) (t : ℝ) := fderiv ℝ (Y t) x

lemma joint (H : Flow F Y) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasFDerivWithinAt (Function.uncurry Y) (D Y (t,x)) (Strip E) (t,x) :=
  (H.2.1.differentiableOn (by simp) (t,x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt

lemma spatial (H : Flow F Y) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    HasFDerivAt (Y t) ((D Y (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  ((joint H ht x).comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (show MapsTo (fun z : E => (t,z)) univ (Strip E) from fun _ _ => ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ

lemma temporal (H : Flow F Y) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    D Y (t,x) (1,0) = F (Y t x) := by
  have h := (joint H ht x).comp_hasDerivWithinAt t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasDerivAt.hasDerivWithinAt
    (show MapsTo (fun r => (r,x)) (Ici 0) (Strip E) from fun _ h => ⟨h, mem_univ _⟩)
  have hu := uniqueDiffOn_Ici 0 t ht
  exact (h.derivWithin hu).symm.trans (((H.2.2 x).1.2 _ ht).derivWithin hu)

/-- Differentiate the equation in the spatial direction, including at the boundary. -/
lemma variation (H : Flow F Y) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (J Y x) (fderiv ℝ F (Y t x) * J Y x t) (Ici 0) t := by
  let B := fderivWithin ℝ (D Y) (Strip E) (t,x)
  have hu : UniqueDiffOn ℝ (Strip E) := (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have hm : (t,x) ∈ Strip E := ⟨ht, mem_univ _⟩
  have hd : HasFDerivWithinAt (D Y) B (Strip E) (t,x) :=
    ((H.2.1.fderivWithin hu (m := 1) (by simp)).differentiableOn one_ne_zero _ hm).hasFDerivWithinAt
  have hs : IsSymmSndFDerivWithinAt ℝ (Function.uncurry Y) (Strip E) (t,x) :=
    (H.2.1 _ hm).isSymmSndFDerivWithinAt (by simp) hu (by
      simpa only [Strip, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq,
        closure_Ioi, closure_univ] using hm) hm
  have hx := (hd.comp x (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
    (show MapsTo (fun z : E => (t,z)) univ (Strip E) from fun _ _ => ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ
  have dx := hx.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (1, (0 : E)) x)
  have dF := (H.1.differentiable (by simp) (Y t x)).hasFDerivAt.comp x
    (spatial H ht x).differentiableAt.hasFDerivAt
  have eqd : (fun z : E => D Y (t,z) (1,0)) = F ∘ Y t := funext (temporal H ht)
  have hdt : HasDerivWithinAt (fun r => D Y (r,x)) (B (1,0)) (Ici 0) t :=
    (hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
      (show MapsTo (fun r => (r,x)) (Ici 0) (Strip E) from fun _ h => ⟨h, mem_univ _⟩)).hasDerivWithinAt
  have dJ := hdt.clm_comp (hasDerivWithinAt_const t (Ici 0) (ContinuousLinearMap.inr ℝ ℝ E))
  have mixed : B (1,0) ∘L ContinuousLinearMap.inr ℝ ℝ E = fderiv ℝ F (Y t x) * J Y x t := by
    ext v
    change B (1,0) (0,v) = _
    rw [show B (1,0) (0,v) = B (0,v) (1,0) from hs.eq _ _]
    rw [← eqd] at dF
    have h := dx.unique dF
    simpa [B, J, Function.comp_def] using DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.comp_zero, add_zero] at dJ
  rw [← mixed]
  exact dJ.congr (fun _ hr => (spatial H hr x).fderiv) (spatial H ht x).fderiv

lemma Jzero (H : Flow F Y) (x : E) : J Y x 0 = 1 := by
  have e : Y 0 = id := funext (fun z => (H.2.2 z).1.1)
  unfold J
  rw [e]
  exact (hasFDerivAt_id (𝕜 := ℝ) x).fderiv

abbrev Mat (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

def A (F : E → E) (Y : ℝ → E → E) (x : E) (t : ℝ) := fderiv ℝ F (Y t x)

def LinearSol (a z : ℝ → Mat E) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt z (a t * z t) (Ici 0) t

/-- Linear uniqueness, both forward and backward on any compact interval. -/
lemma unique (H : Flow F Y) (x : E) {u v : ℝ → Mat E}
    (hu : LinearSol (A F Y x) u) (hv : LinearSol (A F Y x) v)
    {t : ℝ} (ht : 0 ≤ t) : u 0 = v 0 ↔ u t = v t := by
  have hc : ContinuousOn (A F Y x) (Icc 0 t) :=
    (H.1.continuous_fderiv (by simp)).comp_continuousOn
      (show ContinuousOn (fun s => Y s x) (Icc 0 t) from fun s hs =>
        (((H.2.2 x).1.2 s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let V := fun (s : ℝ) (M : Mat E) => A F Y x s * M
  have hl (s : ℝ) (hs : s ∈ Icc 0 t) : LipschitzOnWith C.toNNReal (V s) univ := by
    refine (LipschitzWith.of_dist_le_mul fun a b => ?_).lipschitzOnWith
    simp only [V, dist_eq_norm, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hC s hs).trans (Real.le_coe_toNNReal C)) (norm_nonneg _))
  have cont {w} (hw : LinearSol (A F Y x) w) : ContinuousOn w (Icc 0 t) :=
    fun s hs => (hw s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  constructor
  · intro h
    exact ODE_solution_unique_of_mem_Icc_right
      (fun s hs => hl s (Ico_subset_Icc_self hs)) (cont hu)
      (fun s hs => (hu s hs.1).mono (Ici_subset_Ici.mpr hs.1)) (fun _ _ => mem_univ _)
      (cont hv) (fun s hs => (hv s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun _ _ => mem_univ _) h (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  · intro h
    have d {w} (hw : LinearSol (A F Y x) w) (s) (hs : s ∈ Ioc 0 t) :
        HasDerivWithinAt w (V s (w s)) (Iic s) s :=
      ((hw s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
    exact ODE_solution_unique_of_mem_Icc_left
      (fun s hs => hl s (Ioc_subset_Icc_self hs)) (cont hu) (d hu) (fun _ _ => mem_univ _)
      (cont hv) (d hv) (fun _ _ => mem_univ _) h (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)

lemma times_const (H : Flow F Y) (x : E) (B : Mat E) :
    LinearSol (A F Y x) (fun s => J Y x s * B) := by
  intro t ht
  simpa only [A, mul_assoc] using (variation H x ht).mul_const B

lemma cancel (H : Flow F Y) (x : E) {t : ℝ} (ht : 0 ≤ t) {B C : Mat E}
    (h : J Y x t * B = J Y x t * C) : B = C := by
  have he := (unique H x (times_const H x B) (times_const H x C) ht).mpr h
  simpa [Jzero H] using he

lemma flow_split (H : Flow F Y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    Y (t - s) (Y s x) = Y t x := by
  rw [← flow_add H (sub_nonneg.mpr hst) hs, sub_add_cancel]

lemma Jsplit (H : Flow F Y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    J Y x t = J Y (Y s x) (t-s) * J Y x s := by
  have ye : Y t = Y (t-s) ∘ Y s := funext (fun z => (flow_split H hs hst z).symm)
  unfold J
  rw [ye]
  exact (((spatial H (sub_nonneg.mpr hst) (Y s x)).differentiableAt.hasFDerivAt).comp
    x (spatial H hs x).differentiableAt.hasFDerivAt).fderiv

variable [CompleteSpace E]

lemma self_deriv {f : ℝ → Mat E} {t : ℝ} {M : Mat E}
    (ht : 0 ≤ t) (d : HasDerivWithinAt f M (Ici 0) t)
    (h : ∀ s ≥ 0, IsSelfAdjoint (f s)) : IsSelfAdjoint M := by
  have d' : HasDerivWithinAt f (star M) (Ici 0) t :=
    d.star.congr (fun s hs => (h s hs).star_eq.symm) (h t ht).star_eq.symm
  have hu := uniqueDiffOn_Ici 0 t ht
  exact (d'.derivWithin hu).symm.trans (d.derivWithin hu)

lemma necessary (H : Flow F Y) (h : ∀ t ≥ 0, ∀ x, IsSelfAdjoint (J Y x t)) :
    (∀ x, IsSelfAdjoint (fderiv ℝ F x)) ∧
      ∀ x t, 0 ≤ t → Commute (fderiv ℝ F x) (fderiv ℝ F (Y t x)) := by
  have hc (x : E) (t : ℝ) (ht : 0 ≤ t) :
      IsSelfAdjoint (fderiv ℝ F (Y t x) * J Y x t) :=
    self_deriv ht (variation H x ht) (fun s hs => h s hs x)
  have ha (x) : IsSelfAdjoint (fderiv ℝ F x) := by
    simpa only [Jzero H, (H.2.2 x).1.1, mul_one] using hc x 0 le_rfl
  have hj (x : E) (t : ℝ) (ht : 0 ≤ t) :
      J Y x t * fderiv ℝ F (Y t x) = fderiv ℝ F (Y t x) * J Y x t := by
    simpa only [star_mul, (h t ht x).star_eq, (ha _).star_eq] using (hc x t ht).star_eq
  refine ⟨ha, ?_⟩
  intro x t ht
  rcases ht.eq_or_lt with he|hp
  · subst t
    rw [show Y 0 x = x from (H.2.2 x).1.1]
  have hx (s) (hs : s ∈ Icc 0 t) :
      J Y x s * A F Y x t = A F Y x t * J Y x s := by
    have d := sub_nonneg.mpr hs.2
    have htj := hj (Y s x) (t-s) d
    rw [flow_split H hs.1 hs.2] at htj
    apply cancel H (Y s x) d
    unfold A
    rw [← mul_assoc, ← Jsplit H hs.1 hs.2, hj _ _ ht,
      ← mul_assoc, htj, mul_assoc, ← Jsplit H hs.1 hs.2]
  have dh : HasDerivWithinAt (J Y x) (fderiv ℝ F x) (Icc 0 t) 0 := by
    simpa only [Jzero H, (H.2.2 x).1.1, mul_one] using
      (variation H x (le_refl 0)).mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  have dm := dh.mul_const (A F Y x t)
  have dn := dh.const_mul (A F Y x t)
  have di := dn.congr hx (hx 0 ⟨le_rfl, ht⟩)
  have hu := uniqueDiffOn_Icc hp 0 ⟨le_rfl, ht⟩
  exact (dm.derivWithin hu).symm.trans (di.derivWithin hu)

omit [CompleteSpace E] in
/-- Commutation with every coefficient passes to the solution of the variational equation. -/
lemma commuteJ (H : Flow F Y) (x : E) (B : Mat E)
    (hB : ∀ s ≥ 0, Commute B (A F Y x s)) {t : ℝ} (ht : 0 ≤ t) :
    Commute B (J Y x t) := by
  have hb : LinearSol (A F Y x) (fun s => B * J Y x s) := by
    intro s hs
    have d := (variation H x hs).const_mul B
    change HasDerivWithinAt _ (B * (A F Y x s * J Y x s)) _ _ at d
    rwa [← mul_assoc, (hB s hs).eq, mul_assoc] at d
  exact (unique H x hb (times_const H x B) ht).mp (by simp [Jzero H])

lemma sufficient (H : Flow F Y) (ha : ∀ x, IsSelfAdjoint (fderiv ℝ F x))
    (hc : ∀ x t, 0 ≤ t → Commute (fderiv ℝ F x) (fderiv ℝ F (Y t x))) :
    ∀ t ≥ 0, ∀ x, IsSelfAdjoint (J Y x t) := by
  intro t ht x
  have pair (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) :
      Commute (A F Y x u) (A F Y x v) := by
    have h := hc (Y u x) (v-u) (sub_nonneg.mpr huv)
    rwa [flow_split H hu huv] at h
  have hJ (u : ℝ) (hu : 0 ≤ u) : Commute (A F Y x u) (J Y x u) := by
    apply commuteJ H x _ _ hu
    intro v hv
    rcases le_total u v with h | h
    · exact pair u v hu h
    · exact (pair v u hv h).symm
  have hadj : LinearSol (A F Y x) (fun s => star (J Y x s)) := by
    intro s hs
    have d : HasDerivWithinAt (J Y x) (A F Y x s * J Y x s) (Ici 0) s :=
      variation H x hs
    have ds := d.star
    have hself : star (A F Y x s) = A F Y x s := (ha _).star_eq
    rwa [(hJ s hs).eq, star_mul, hself] at ds
  have hsol : LinearSol (A F Y x) (J Y x) := fun _ hs => variation H x hs
  exact (unique H x hadj hsol ht).mp (by simp [Jzero H])

lemma criterion (H : Flow F Y) :
    (∀ t ≥ 0, Conservative (Y t)) ↔
      (∀ x, IsSelfAdjoint (fderiv ℝ F x)) ∧
        ∀ x t, 0 ≤ t → Commute (fderiv ℝ F x) (fderiv ℝ F (Y t x)) := by
  have iffJ (t : ℝ) (ht : 0 ≤ t) :
      Conservative (Y t) ↔ ∀ x, IsSelfAdjoint (J Y x t) :=
    conservative_iff (fun z => (spatial H ht z).differentiableAt)
  exact ⟨fun h => necessary H (fun t ht => (iffJ t ht).mp (h t ht)),
    fun h t ht => (iffJ t ht).mpr (sufficient H h.1 h.2 t ht)⟩

end
end Flow449400

theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F Y H
  exact Flow449400.criterion H

