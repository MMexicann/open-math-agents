import OMAStatements.S_mo_356074
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Perfect
import Mathlib.Topology.UnitInterval
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Choose
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# No sufficient condition on f alone for local constancy

Credit: @MMexicann
Source: https://mathoverflow.net/questions/356074

Multiply a smooth embedding's coordinates by a locally finite family of bumps.
Choose independent coefficient bounds to keep both strict inequalities, even if
their margins tend to zero at infinity. A dense open condition on the coefficient
cube separates two points of each basis open. The Baire theorem enforces them
all at once. Finally verify the local operator properties of both Laplacians.
-/

namespace OMA.Flat

open TopologicalSpace Function Set
open scoped Topology

/-- Baire category in a compact cube gives a small perturbation which is
nonconstant on every nonempty open set. -/
theorem generic {M ι : Type} [TopologicalSpace M] [SecondCountableTopology M]
    (u : M → ℝ) (ψ : ι → M → ℝ)
    (hfin : LocallyFinite (fun i => Function.support (ψ i)))
    (sep : ∀ s : Set M, IsOpen s → s.Nonempty → ∃ x ∈ s, ∃ y ∈ s, ∃ i, ψ i x ≠ ψ i y)
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ t : ι → ℝ, (∀ i, |t i| ≤ ε i) ∧
      ∀ s : Set M, IsOpen s → s.Nonempty →
        ∃ x ∈ s, ∃ y ∈ s,
          u x + (∑ᶠ i, t i * ψ i x) ≠ u y + (∑ᶠ i, t i * ψ i y) := by
  classical
  let J (x : M) := (hfin.point_finite x).toFinset
  let G (x : M) (p : ι → unitInterval) :=
    u x + ∑ j ∈ J x, ε j * (p j : ℝ) * ψ j x
  have hc (x : M) : Continuous (G x) := by
    refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply j))).mul
      continuous_const
  have change (x : M) (p : ι → unitInterval) (i : ι) (r : unitInterval) :
      G x (update p i r) - G x p = ε i * ((r : ℝ) - (p i : ℝ)) * ψ i x := by
    unfold G
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [update_self, ← sub_mul, ← mul_sub]
    · intro j _ hj
      rw [update_of_ne hj, sub_self]
    · intro hi
      have hz : ψ i x = 0 := by
        by_contra hn
        exact hi ((hfin.point_finite x).mem_toFinset.mpr hn)
      rw [hz, mul_zero, mul_zero, sub_self]
  have hd (x y : M) (i : ι) (hi : ψ i x ≠ ψ i y) :
      Dense {p | G x p ≠ G y p} := by
    refine dense_iff_inter_open.mpr ?_
    rintro U hU ⟨p, hp⟩
    by_cases h : G x p = G y p
    · have hcont : Continuous fun r : unitInterval => update p i r :=
        continuous_const.update i continuous_id
      have hmem : {r | update p i r ∈ U} ∈ 𝓝 (p i) := by
        apply (hU.preimage hcont).mem_nhds
        change update p i (p i) ∈ U
        rwa [update_eq_self]
      obtain ⟨r, hr, hU'⟩ := Filter.nonempty_of_mem (inter_mem_nhdsWithin {p i}ᶜ hmem)
      refine ⟨update p i r, hU', ?_⟩
      change G x (update p i r) ≠ G y (update p i r)
      intro he
      have he' := congrArg₂ (fun a b : ℝ => a - b) he h
      change G x (update p i r) - G x p = G y (update p i r) - G y p at he'
      rw [change, change] at he'
      have hn : (r : ℝ) ≠ (p i : ℝ) := fun h' => hr (Subtype.ext h')
      exact hi (mul_left_cancel₀ (mul_ne_zero (hε i).ne' (sub_ne_zero.mpr hn)) he')
    · exact ⟨p, hp, h⟩
  obtain ⟨B, hB, he, hb⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable B := hB.to_subtype
  have pairs (s : B) : ∃ x ∈ s.val, ∃ y ∈ s.val, ∃ i, ψ i x ≠ ψ i y := by
    apply sep _ (hb.isOpen s.property)
    exact Set.nonempty_iff_ne_empty.mpr fun h => he (h ▸ s.property)
  choose x hx y hy i hi using pairs
  let good (s : B) := {p | G (x s) p ≠ G (y s) p}
  have hgood : Dense (⋂ s : B, good s) :=
    dense_iInter_of_isOpen (fun s => isOpen_ne_fun (hc (x s)) (hc (y s)))
      (fun s => hd _ _ (i s) (hi s))
  obtain ⟨p, hp⟩ := hgood.nonempty
  refine ⟨fun j => ε j * (p j : ℝ), ?_, ?_⟩
  · intro j
    rw [abs_of_nonneg (mul_nonneg (hε j).le (p j).property.1)]
    exact mul_le_of_le_one_right (hε j).le (p j).property.2
  · have eq (z : M) : u z + (∑ᶠ j, ε j * (p j : ℝ) * ψ j z) = G z p := by
      unfold G
      congr 1
      refine finsum_eq_sum_of_support_subset _ ?_
      intro j hj
      refine (hfin.point_finite z).mem_toFinset.mpr ?_
      change ψ j z ≠ 0
      intro hz
      exact hj (by simp [hz])
    rintro s hs ⟨z, hz⟩
    obtain ⟨v, hv, _, hvs⟩ := hb.exists_subset_of_mem_open hz hs
    let V : B := ⟨v, hv⟩
    refine ⟨x V, hvs (hx V), y V, hvs (hy V), ?_⟩
    rw [eq, eq]
    exact Set.mem_iInter.mp hp V

end OMA.Flat

namespace OMA.Flat

open scoped ContDiff Manifold Topology
open Filter Set TopologicalSpace

/-- A locally finite family of compactly supported smooth functions separating
some pair of points in every nonempty open set. On the core of a bump the
products with coordinate functions agree with the given embedding. -/
theorem bumps {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [∀ x : M, NeBot (𝓝[≠] x)]
    (he : ∃ n : ℕ, ∃ e : M → EuclideanSpace ℝ (Fin n),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧ Function.Injective e) :
    ∃ (ι : Type) (ψ : ι → M → ℝ), Countable ι ∧
      (∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (ψ i)) ∧ (∀ i, HasCompactSupport (ψ i)) ∧
      LocallyFinite (fun i => Function.support (ψ i)) ∧
      ∀ s : Set M, IsOpen s → s.Nonempty → ∃ x ∈ s, ∃ y ∈ s, ∃ i, ψ i x ≠ ψ i y := by
  obtain ⟨n, e, he, hinj⟩ := he
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨ι, f, _⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ,E)
    (U := fun _ : M => univ) (isClosed_univ : IsClosed (univ : Set M)) (fun _ _ => univ_mem)
  have : Countable ι := Set.countable_univ_iff.mp
    (f.locallyFinite.countable_univ fun i => ⟨f.c i, by simp⟩)
  let ψ : ι × Fin n → M → ℝ := fun i x => f i.1 x * e x i.2
  refine ⟨ι × Fin n, ψ, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i
    have hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => e x i.2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i.2).contMDiff.comp he
    exact (f i.1).contMDiff.mul hc
  · intro i
    exact (f i.1).hasCompactSupport.mul_right (f' := fun x => e x i.2)
  · intro x
    obtain ⟨t, ht, hfin⟩ := f.locallyFinite x
    refine ⟨t, ht, (hfin.prod (Set.finite_univ (α := Fin n))).subset ?_⟩
    rintro ⟨i, j⟩ ⟨y, hy, hyt⟩
    refine ⟨⟨y, ?_, hyt⟩, mem_univ _⟩
    show f i y ≠ 0
    intro hz
    exact hy (show f i y * e y j = 0 by rw [hz, zero_mul])
  · rintro s hs ⟨x, hx⟩
    obtain ⟨i, hi⟩ := f.eventuallyEq_one' x (mem_univ x)
    have h₁ : ∀ᶠ y in 𝓝[≠] x, y ∈ s := mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hx)
    have h₂ : ∀ᶠ y in 𝓝[≠] x, f i y = 1 := hi.filter_mono nhdsWithin_le_nhds
    have h₃ : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
    obtain ⟨y, hy, hiy, hyx⟩ := (h₁.and (h₂.and h₃)).exists
    refine ⟨x, hx, y, hy, ?_⟩
    by_contra! h
    apply hyx
    apply hinj
    ext j
    have hix : f i x = 1 := hi.eq_of_nhds
    simpa only [ψ, hix, hiy, one_mul] using (h (i, j)).symm

end OMA.Flat

namespace OMA.Flat

/-- Give each perturbation a positive share of the pointwise error allowance.
The ratio to the allowance is bounded on each compact support separately. -/
theorem small {M ι : Type} [TopologicalSpace M] [Countable ι]
    (g : M → ℝ) (hg : Continuous g) (hp : ∀ x, 0 < g x)
    (ψ : ι → M → ℝ) (hc : ∀ i, Continuous (ψ i)) (hk : ∀ i, HasCompactSupport (ψ i)) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ ∀ t : ι → ℝ, (∀ i, |t i| ≤ ε i) →
      ∀ x : M, ∀ s : Finset ι, |∑ i ∈ s, t i * ψ i x| < g x := by
  have hbound : ∀ i, ∃ B : ℝ, 0 < B ∧ ∀ x, |ψ i x| ≤ B * g x := by
    intro i
    have hcont : Continuous fun x => |ψ i x| / g x :=
      (hc i).abs.div hg (fun x => (hp x).ne')
    obtain ⟨C, hC⟩ := (hk i).isCompact.bddAbove_image hcont.continuousOn
    have hpos : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨max 1 C, hpos, fun x => ?_⟩
    by_cases hx : ψ i x = 0
    · rw [hx, abs_zero]
      exact (mul_pos hpos (hp x)).le
    · exact (div_le_iff₀ (hp x)).mp
        ((hC ⟨x, subset_tsupport _ hx, rfl⟩).trans (le_max_right _ _))
  choose B hB hb using hbound
  obtain ⟨w, hw, c, hwc, hlt⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ι
  have hw' : ∀ i, 0 < (w i : ℝ) := fun i => NNReal.coe_pos.mpr (hw i)
  refine ⟨fun i => (w i : ℝ) / B i, fun i => div_pos (hw' i) (hB i), ?_⟩
  intro t ht x s
  have hs : (∑ i ∈ s, (w i : ℝ)) < 1 := by
    have h := sum_le_hasSum s (fun i _ => (hw i).le) hwc
    simpa only [NNReal.coe_sum, NNReal.coe_one] using NNReal.coe_lt_coe.mpr (h.trans_lt hlt)
  calc
    |∑ i ∈ s, t i * ψ i x| ≤ ∑ i ∈ s, |t i * ψ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (w i : ℝ) * g x := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      calc
        |t i| * |ψ i x| ≤ |t i| * (B i * g x) :=
          mul_le_mul_of_nonneg_left (hb i x) (abs_nonneg _)
        _ ≤ (w i : ℝ) * g x := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (hB i)).mp (ht i)) (hp x).le
    _ < g x := by
      rw [← Finset.sum_mul]
      exact (mul_lt_mul_of_pos_right hs (hp x)).trans_eq (one_mul _)

end OMA.Flat

namespace OMA.Flat

open scoped Topology
open Filter TopologicalSpace

/-- A chart transports punctured neighbourhoods from positive-dimensional
Euclidean space to the manifold. -/
theorem perfect {n : ℕ} (hn : 0 < n) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) : NeBot (𝓝[≠] x) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ _
  have h : Tendsto e.symm (𝓝[≠] (e x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.tendsto_symm hx).mono_left nhdsWithin_le_nhds, ?_⟩
    have hne := e.symm.eventually_ne_nhdsWithin (e.map_source hx)
    rw [e.left_inv hx] at hne
    exact hne
  exact h.neBot

theorem sc {n : ℕ} (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M] :
    SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M

end OMA.Flat

open scoped Manifold ContDiff Topology Laplacian

namespace OMA.Flat

theorem smooth_laplacian {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (Δ v) := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ v)) := h₁.fderiv_right (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply ContDiff.sum
  intro i _
  simp only [iteratedFDeriv_two_apply]
  exact (h₂.clm_apply contDiff_const).clm_apply contDiff_const

theorem laplace_rules (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let D := fun v : E → ℝ => Δ v
    (∀ v, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (D v)) ∧
    (∀ v w, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w →
      ∀ a : ℝ, D (fun x => v x + a * w x) = fun x => D v x + a * D w x) ∧
    (∀ v w, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ v → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w →
      ∀ x, v =ᶠ[𝓝 x] w → D v x = D w x) := by
  intro E D
  refine ⟨fun v hv => (smooth_laplacian hv.contDiff).contMDiff, ?_, ?_⟩
  · intro v w hv hw a
    funext x
    have hv' : ContDiffAt ℝ 2 v x := hv.contDiff.contDiffAt.of_le (by simp)
    have hw' : ContDiffAt ℝ 2 w x := hw.contDiff.contDiffAt.of_le (by simp)
    have ha : ContDiffAt ℝ 2 (a • w) x := hw'.const_smul a
    change Δ (v + a • w) x = Δ v x + a • Δ w x
    rw [hv'.laplacian_add ha, InnerProductSpace.laplacian_smul a hw']
  · intro v w _ _ x h
    exact (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds

end OMA.Flat

namespace OMA.Flat

open OMA.S_mo_356074 Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [∀ x : M, NeBot (𝓝[≠] x)]

/-- Use a single finite set of indices on an entire neighborhood. This lets us
apply a local operator without commuting it with an infinite sum. -/
theorem finite_near {X ι : Type} [TopologicalSpace X] (ψ : ι → X → ℝ)
    (hl : LocallyFinite (fun i => Function.support (ψ i))) (t : ι → ℝ) (x : X) :
    ∃ s : Finset ι, ∀ᶠ y in 𝓝 x, (∑ᶠ i, t i * ψ i y) = ∑ i ∈ s, t i * ψ i y := by
  classical
  obtain ⟨U, hU, hfin⟩ := hl x
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [hU] with y hy
  refine finsum_eq_sum_of_support_subset _ ?_
  intro i hi
  refine hfin.mem_toFinset.mpr ⟨y, ?_, hy⟩
  show ψ i y ≠ 0
  intro hz
  exact hi (by simp [hz])

/- The perturbation argument uses only the smoothness, linearity and locality
of the differential operator. No global lower bounds on B or on -u are needed. -/
set_option maxHeartbeats 800000 in
theorem perturb
    (embed : ∃ n : ℕ, ∃ e : M → EuclideanSpace ℝ (Fin n),
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧ Function.Injective e)
    (D : (M → ℝ) → M → ℝ)
    (rules : (∀ v, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ v → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (D v)) ∧
      (∀ v w, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ v → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w →
        ∀ a : ℝ, D (fun x => v x + a * w x) = fun x => D v x + a * D w x) ∧
      (∀ v w, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ v → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w →
        ∀ x, v =ᶠ[𝓝 x] w → D v x = D w x)) :
    NoCriterion E D := by
  classical
  obtain ⟨pres, lin, loc⟩ := rules
  rintro f hf _ ⟨u, B, hu, hB, neg, pos, eq⟩
  obtain ⟨ι, ψ, hι, hψ, hk, hl, sep⟩ := bumps embed
  let L (i : ι) (x : M) := D (ψ i) x + f x * ψ i x
  have hc (i : ι) : Continuous (L i) :=
    (pres _ (hψ i)).continuous.add (hf.continuous.mul (hψ i).continuous)
  have hzero : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (0 : M → ℝ) := contMDiff_const
  have hz (x : M) : D 0 x = 0 := by
    have h := congrFun (lin 0 0 hzero hzero 1) x
    simp only [Pi.zero_apply, mul_zero, add_zero, one_mul] at h
    change D 0 x = D 0 x + D 0 x at h
    linarith only [h]
  have hL (i : ι) : HasCompactSupport (L i) := by
    apply HasCompactSupport.of_support_subset_isCompact (hk i).isCompact
    intro x hx
    by_contra hn
    have hn' := notMem_tsupport_iff_eventuallyEq.mp hn
    apply hx
    have hx' : ψ i x = 0 := hn'.eq_of_nhds
    simp only [L, loc _ _ (hψ i) hzero x hn', hz, hx', mul_zero, add_zero]
  obtain ⟨a, ha, ha'⟩ := small (fun x => -u x) hu.continuous.neg
    (fun x => neg_pos.mpr (neg x)) ψ (fun i => (hψ i).continuous) hk
  obtain ⟨b, hb, hb'⟩ := small B hB.continuous pos L hc hL
  obtain ⟨t, ht, flat⟩ := generic u ψ hl sep (fun i => min (a i) (b i))
    (fun i => lt_min (ha i) (hb i))
  have A := ha' t (fun i => (ht i).trans (min_le_left _ _))
  have C := hb' t (fun i => (ht i).trans (min_le_right _ _))
  let v (x : M) := u x + ∑ᶠ i, t i * ψ i x
  have htψ (i : ι) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x => t i * ψ i x) :=
    contMDiff_const.mul (hψ i)
  have hv : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ v := by
    refine hu.add (contMDiff_finsum htψ (hl.subset fun i x hx => ?_))
    show ψ i x ≠ 0
    intro h
    exact hx (by simp [h])
  let w (s : Finset ι) (x : M) := u x + ∑ i ∈ s, t i * ψ i x
  have hw (s : Finset ι) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (w s) :=
    hu.add (contMDiff_finsetSum (t := s) fun i _ => htψ i)
  have hwD (s : Finset ι) (x : M) : D (w s) x = D u x + ∑ i ∈ s, t i * D (ψ i) x := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hw' : w (insert i s) = fun y => w s y + t i * ψ i y := by
        funext y
        simp only [w, Finset.sum_insert hi]
        ring
      rw [hw', lin _ _ (hw s) (hψ i)]
      change D (w s) x + t i * D (ψ i) x = _
      rw [ih, Finset.sum_insert hi]
      ring
  refine ⟨v, fun x => D v x + f x * v x,
    ⟨hv, (pres _ hv).add (hf.mul hv), ?_, ?_, fun _ => rfl⟩, flat⟩
  · intro x
    obtain ⟨s, hs⟩ := finite_near ψ hl t x
    change u x + (∑ᶠ i, t i * ψ i x) < 0
    rw [Filter.EventuallyEq.eq_of_nhds hs]
    linarith only [(abs_lt.mp (A x s)).2]
  · intro x
    obtain ⟨s, hs⟩ := finite_near ψ hl t x
    have hh : v =ᶠ[𝓝 x] w s := hs.mono (fun y hy => congrArg (u y + ·) hy)
    have hpair : D v x + f x * v x = B x + ∑ i ∈ s, t i * L i x := by
      rw [loc _ _ hv (hw s) x hh, hh.eq_of_nhds, hwD, ← eq x]
      unfold w
      rw [mul_add, Finset.mul_sum]
      have hsum : (∑ i ∈ s, t i * L i x) = (∑ i ∈ s, t i * D (ψ i) x) +
          ∑ i ∈ s, f x * (t i * ψ i x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold L
        ring
      rw [hsum]
      ring
    change 0 < D v x + f x * v x
    rw [hpair]
    linarith only [(abs_lt.mp (C x s)).1]

end OMA.Flat

open scoped Manifold ContDiff Topology

namespace OMA.Flat

open OMA.S_mo_356074 Filter

section Local

variable {n : ℕ} {x : LBModel n} {v w ρ : LBModel n → ℝ}
  {A : LBModel n → Matrix (Fin n) (Fin n) ℝ}

theorem lbPartial_smooth (i : Fin n) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (lbPartial i v) x :=
  (hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem lbFlux_smooth (i : Fin n)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) x)
    (hρ : ContDiffAt ℝ ∞ ρ x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (lbFlux A ρ i v) x := by
  unfold lbFlux
  exact ContDiffAt.sum fun j _ => (hρ.mul (hA i j)).mul (lbPartial_smooth j hv)

theorem lbLocal_smooth
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) x)
    (hρ : ContDiffAt ℝ ∞ ρ x) (hpos : 0 < ρ x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (lbLocal A ρ v) x := by
  unfold lbLocal
  exact (hρ.inv hpos.ne').mul (ContDiffAt.sum fun i _ =>
    lbPartial_smooth i (lbFlux_smooth i hA hρ hv))

theorem lbPartial_add (i : Fin n) (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (a : ℝ) :
    lbPartial i (fun z => v z + a * w z) x = lbPartial i v x + a * lbPartial i w x := by
  have dv := hv.differentiableAt (by simp)
  have dw := hw.differentiableAt (by simp)
  unfold lbPartial
  rw [fderiv_fun_add dv (dw.const_mul a), fderiv_const_mul dw a]
  rfl

theorem lbPartial_congr (i : Fin n) (h : v =ᶠ[𝓝 x] w) :
    lbPartial i v x = lbPartial i w x := by
  unfold lbPartial
  rw [h.fderiv_eq]

theorem lbLocal_congr (A : LBModel n → Matrix (Fin n) (Fin n) ℝ)
    (ρ : LBModel n → ℝ) (h : v =ᶠ[𝓝 x] w) :
    lbLocal A ρ v x = lbLocal A ρ w x := by
  unfold lbLocal
  refine congrArg ((ρ x)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => lbPartial_congr i ?_)
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact Finset.sum_congr rfl fun j _ => congrArg (ρ z * A z i j * ·) (lbPartial_congr j hz)

theorem lbLocal_add {U : Set (LBModel n)} (hx : U ∈ 𝓝 x)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) x)
    (hρ : ContDiffAt ℝ ∞ ρ x)
    (hv : ∀ z ∈ U, ContDiffAt ℝ ∞ v z) (hw : ∀ z ∈ U, ContDiffAt ℝ ∞ w z)
    (a : ℝ) :
    lbLocal A ρ (fun z => v z + a * w z) x = lbLocal A ρ v x + a * lbLocal A ρ w x := by
  have hflux (i : Fin n) : lbFlux A ρ i (fun z => v z + a * w z) =ᶠ[𝓝 x]
      fun z => lbFlux A ρ i v z + a * lbFlux A ρ i w z := by
    filter_upwards [hx] with z hz
    unfold lbFlux
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lbPartial_add j (hv z hz) (hw z hz)]
    ring
  unfold lbLocal
  calc
    _ = (ρ x)⁻¹ * ∑ i, (lbPartial i (lbFlux A ρ i v) x +
        a * lbPartial i (lbFlux A ρ i w) x) := by
      refine congrArg ((ρ x)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
      exact (lbPartial_congr i (hflux i)).trans (lbPartial_add i
        (lbFlux_smooth i hA hρ (hv _ (mem_of_mem_nhds hx)))
        (lbFlux_smooth i hA hρ (hw _ (mem_of_mem_nhds hx))) a)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

end Local

section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (LBModel n) M]
  [IsManifold 𝓘(ℝ, LBModel n) ∞ M]

theorem lbPullback (p : M) {v : M → ℝ}
    (hv : ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ v) :
    ∀ z ∈ (chartAt (LBModel n) p).target,
      ContDiffAt ℝ ∞ (v ∘ (chartAt (LBModel n) p).symm) z := by
  intro z hz
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ, LBModel n)) (n := ∞) (x := p)).contMDiffAt
    ((chartAt (LBModel n) p).open_target.mem_nhds hz)
  exact ((hv _).comp z hc).contDiffAt

theorem beltrami_props {D : (M → ℝ) → M → ℝ} (hD : IsLaplaceBeltrami n D) :
    (∀ v, ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ v →
      ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ (D v)) ∧
    (∀ v w, ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ v →
      ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ w →
      ∀ a : ℝ, D (fun x => v x + a * w x) = fun x => D v x + a * D w x) ∧
    (∀ v w, ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ v →
      ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ w →
      ∀ x, v =ᶠ[𝓝 x] w → D v x = D w x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv x
    obtain ⟨A, ρ, hA, hρ, hpos, he⟩ := hD x
    let e := chartAt (LBModel n) x
    have hx : x ∈ e.source := mem_chart_source _ _
    have ht := e.map_source hx
    have hu := e.open_target.mem_nhds ht
    have hs := e.open_source.mem_nhds hx
    have hc := (contMDiffOn_chart (I := 𝓘(ℝ, LBModel n)) (n := ∞) (x := x)).contMDiffAt hs
    have hm := lbLocal_smooth (A := A) (fun i j => (hA i j).contDiffAt hu) (hρ.contDiffAt hu)
      (hpos _ ht).2.1 (lbPullback x hv _ ht)
    apply (hm.contMDiffAt.comp x hc).congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    exact he v hv y hy
  · intro v w hv hw a
    have hvw : ContMDiff 𝓘(ℝ, LBModel n) 𝓘(ℝ, ℝ) ∞ (fun x => v x + a * w x) :=
      hv.add (contMDiff_const.mul hw)
    funext x
    obtain ⟨A, ρ, hA, hρ, _, he⟩ := hD x
    have hx := mem_chart_source (LBModel n) x
    have hu := chart_target_mem_nhds (LBModel n) x
    rw [he _ hvw x hx, he _ hv x hx, he _ hw x hx]
    exact lbLocal_add (A := A) hu (fun i j => (hA i j).contDiffAt hu) (hρ.contDiffAt hu)
      (lbPullback x hv) (lbPullback x hw) a
  · intro v w hv hw x h
    obtain ⟨A, ρ, _, _, _, he⟩ := hD x
    let e := chartAt (LBModel n) x
    have hx : x ∈ e.source := mem_chart_source _ _
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      rw [← e.symm_map_nhds_eq hx]
      exact le_rfl
    rw [he _ hv x hx, he _ hw x hx]
    exact lbLocal_congr A ρ (h.comp_tendsto ht)

end Manifold

end OMA.Flat

open scoped ContDiff Manifold Topology Laplacian
open Filter OMA.Flat OMA.S_mo_356074 TopologicalSpace

namespace OMA.Flat

/-- In dimension zero the equation is inconsistent at a zero of f. -/
theorem vacuous {M : Type} [TopologicalSpace M] [ChartedSpace (LBModel 0) M]
    (D : (M → ℝ) → M → ℝ)
    (h : ∀ u, ContMDiff 𝓘(ℝ,LBModel 0) 𝓘(ℝ,ℝ) ∞ u → ∀ x, D u x = 0) :
    NoCriterion (LBModel 0) D := by
  rintro f _ ⟨x, hx⟩ ⟨u, B, hu, _, _, hpos, heq⟩
  have he := heq x
  rw [h u hu x, hx, zero_mul, add_zero] at he
  exact ((hpos x).ne he).elim

theorem euclidean (n : ℕ) :
    NoCriterion (LBModel n) (fun v : LBModel n → ℝ => Δ v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply vacuous
    intro u _ x
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, LBModel]
  · have : ∀ x : LBModel n, NeBot (𝓝[≠] x) := OMA.Flat.perfect hn (LBModel n)
    exact perturb (E := LBModel n) ⟨n, id, contMDiff_id, Function.injective_id⟩ _ (laplace_rules n)

theorem closed_zero {M : Type} [TopologicalSpace M] [ChartedSpace (LBModel 0) M]
    (D : (M → ℝ) → M → ℝ) (hD : IsLaplaceBeltrami 0 D) :
    NoCriterion (LBModel 0) D := by
  apply vacuous
  intro u hu x
  obtain ⟨A, ρ, _, _, _, h⟩ := hD x
  rw [h u hu x (mem_chart_source _ x)]
  simp [lbLocal]

end OMA.Flat

theorem OMA.solution : type_of% @OMA.S_mo_356074.main := by
  refine ⟨euclidean, ?_⟩
  intro n M top haus comp charts mf D hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact closed_zero D hD
  have : ∀ x : M, NeBot (𝓝[≠] x) := OMA.Flat.perfect hn M
  have : SecondCountableTopology M := sc (n := n) M
  obtain ⟨k, e, he, hj, _⟩ := exists_embedding_euclidean_of_compact
    (I := 𝓘(ℝ, LBModel n)) (M := M)
  exact perturb (E := LBModel n) ⟨k, e, he, hj.injective⟩ D (beltrami_props hD)
