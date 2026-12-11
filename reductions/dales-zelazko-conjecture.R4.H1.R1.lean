import OMAReductions.R_dales_zelazko_conjecture_R4

-- Reduction dales-zelazko-conjecture.R4.H1.R1
-- Credit: @MMexicann
-- A faithful simple quotient has a coefficient obtained by separating
-- the tuple of generators from the closure of its right translates by M.
-- Compactness and closed range of the coefficient operator are separate
-- analytic questions. Together they imply finite rank by open mapping.
-- The kernel is exactly M, so the faithful quotient action finishes.

namespace OMA.R_dales_zelazko_conjecture_R4_H1_R1

/-- Compactness of the orbit map for a separating coefficient. -/
def H1 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0) →
    (∀ (M : Ideal B), M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖) →
    (TopologicalSpace.SeparableSpace B → ∀ v : B,
      { w ∈ spectrum ℂ v |
        (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
        ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
          ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
            (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
            Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable) →
    (∀ (v : B) (w : ℂ), w ∈ frontier (spectrum ℂ v) →
      (∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0) →
      ∀ (M : Ideal B), M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    ∀ M : Ideal B, M.IsMaximal → (∀ a : B, (∀ x : B, a * x ∈ M) → a = 0) →
    ∀ F : Finset B, Ideal.span (F : Set B) = M →
    ∀ f : (↥F → B) →L[ℂ] ℂ, f (fun a => (a : B)) = 1 →
    (∀ d ∈ M, f (fun a => (a : B) * d) = 0) →
    ∀ T : B →L[ℂ] (B →L[ℂ] ℂ), (∀ d x, T d x = f (fun a => (a : B) * (x * d))) →
    IsCompactOperator T

/-- Norm closedness of the space of translates of such a coefficient. -/
def H2 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0) →
    (∀ (M : Ideal B), M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖) →
    (TopologicalSpace.SeparableSpace B → ∀ v : B,
      { w ∈ spectrum ℂ v |
        (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
        ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
          ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
            (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
            Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable) →
    (∀ (v : B) (w : ℂ), w ∈ frontier (spectrum ℂ v) →
      (∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0) →
      ∀ (M : Ideal B), M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    ∀ M : Ideal B, M.IsMaximal → (∀ a : B, (∀ x : B, a * x ∈ M) → a = 0) →
    ∀ F : Finset B, Ideal.span (F : Set B) = M →
    ∀ f : (↥F → B) →L[ℂ] ℂ, f (fun a => (a : B)) = 1 →
    (∀ d ∈ M, f (fun a => (a : B) * d) = 0) →
    ∀ T : B →L[ℂ] (B →L[ℂ] ℂ), (∀ d x, T d x = f (fun a => (a : B) * (x * d))) →
    IsClosed (Set.range T)

lemma separate_generators {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (M : Ideal B) (F : Finset B)
    (hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖) :
    ∃ f : (↥F → B) →L[ℂ] ℂ, f (fun a => (a : B)) = 1 ∧
      ∀ d ∈ M, f (fun a => (a : B) * d) = 0 := by
  let T : B →ₗ[ℂ] (↥F → B) :=
    { toFun := fun d a => (a : B) * d
      map_add' := fun x y => funext fun a => mul_add (a : B) x y
      map_smul' := fun c d => funext fun a => mul_smul_comm c (a : B) d }
  let S := (M.restrictScalars ℂ).map T
  let v : ↥F → B := fun a => (a : B)
  have hv : v ∉ S.topologicalClosure := by
    intro hv
    obtain ⟨ε, hε, hg⟩ := hgap
    change v ∈ closure (S : Set (↥F → B)) at hv
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
    change ∃ d ∈ M, T d = y at hy
    obtain ⟨d, hd, rfl⟩ := hy
    obtain ⟨a, ha, hle⟩ := hg d hd
    rw [dist_eq_norm] at hdist
    exact (not_lt_of_ge hle) ((pi_norm_lt_iff hε).mp hdist ⟨a, ha⟩)
  have : IsClosed (S.topologicalClosure : Set (↥F → B)) := S.isClosed_topologicalClosure
  have hq : S.topologicalClosure.mkQL v ≠ 0 :=
    fun h => hv ((Submodule.Quotient.mk_eq_zero S.topologicalClosure).mp h)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hq
  refine ⟨g.comp S.topologicalClosure.mkQL, hg, ?_⟩
  intro d hd
  have hd' : T d ∈ S := ⟨d, hd, rfl⟩
  have hz : S.topologicalClosure.mkQL (T d) = 0 :=
    (Submodule.Quotient.mk_eq_zero S.topologicalClosure).mpr (S.le_topologicalClosure hd')
  change g (S.topologicalClosure.mkQL (T d)) = 0
  rw [hz, map_zero]

lemma finite_of_compact_closed {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (hc : IsCompactOperator T) (hr : IsClosed (Set.range T)) :
    Module.Finite ℂ (LinearMap.range T.toLinearMap) := by
  have : CompleteSpace T.range := hr.completeSpace_coe
  have ho : IsOpenMap T.rangeRestrict :=
    T.rangeRestrict.isOpenMap T.toLinearMap.surjective_rangeRestrict
  have hc' : IsCompactOperator T.rangeRestrict :=
    hc.codRestrict (V := T.range) (fun x => T.mem_range_self x) hr
  obtain ⟨K, hK, hpre⟩ := hc'
  have hn : K ∈ nhds (T.rangeRestrict 0) := ho.nhds_le 0 hpre
  have : LocallyCompactSpace T.range := hK.locallyCompactSpace_of_mem_nhds_of_addGroup hn
  exact FiniteDimensional.of_locallyCompactSpace ℂ

lemma mem_iff_translate_zero {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (M : Ideal B) (hM : M.IsMaximal) (φ : B →ₗ[ℂ] ℂ)
    (h1 : φ 1 = 1) (hzero : ∀ d ∈ M, φ d = 0) (d : B) :
    d ∈ M ↔ ∀ x : B, φ (x * d) = 0 := by
  refine ⟨fun hd x => hzero _ (M.mul_mem_left x hd), ?_⟩
  intro h
  by_contra hd
  obtain ⟨x, i, hi, hxi⟩ := hM.exists_inv hd
  have he := congrArg φ hxi
  rw [map_add, h x, hzero i hi, h1, add_zero] at he
  exact zero_ne_one he

lemma finite_of_coefficient {B : Type} [NormedRing B] [NormedAlgebra ℂ B]
    (M : Ideal B) (hM : M.IsMaximal)
    (hfaith : ∀ a : B, (∀ x : B, a * x ∈ M) → a = 0)
    (φ : B →L[ℂ] ℂ) (h1 : φ 1 = 1) (hzero : ∀ d ∈ M, φ d = 0)
    (T : B →L[ℂ] (B →L[ℂ] ℂ)) (he : ∀ d x, T d x = φ (x * d))
    (hfin : Module.Finite ℂ T.range) :
    Module.Finite ℂ B := by
  have hker : LinearMap.ker T.toLinearMap = M.restrictScalars ℂ := by
    apply Submodule.ext
    intro d
    change (T d = 0) ↔ d ∈ M
    rw [mem_iff_translate_zero M hM φ.toLinearMap h1 hzero d]
    constructor
    · intro hd x
      change φ (x * d) = 0
      rw [← he, hd]
      rfl
    · intro hd
      exact ContinuousLinearMap.ext fun x => (he d x).trans (hd x)
  have hQ : Module.Finite ℂ (B ⧸ M) := by
    change Module.Finite ℂ (B ⧸ M.restrictScalars ℂ)
    rw [← hker]
    exact Module.Finite.equiv T.toLinearMap.quotKerEquivRange.symm
  let A : B →ₗ[ℂ] ((B ⧸ M) →ₗ[ℂ] (B ⧸ M)) :=
    (Algebra.lsmul ℂ ℂ (B ⧸ M) (A := B)).toLinearMap
  apply FiniteDimensional.of_injective A
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  apply hfaith a
  intro x
  apply (Submodule.Quotient.mk_eq_zero M).mp
  exact LinearMap.congr_fun ha (Submodule.Quotient.mk x)

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R4.H1 := by
  intro hc hr B _ _ _ hjust hss hprime hprim hsoc hgap hcount hfront hfg
  obtain ⟨M, hM, hfaith⟩ := hprim
  obtain ⟨F, hF⟩ := hfg M hM
  obtain ⟨f, hf, hz⟩ := separate_generators M F (hgap M hM F hF)
  let A : B →L[ℂ] (↥F → B) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.mul ℂ B (a : B)
  let φ : B →L[ℂ] ℂ := f.comp A
  have h1 : φ 1 = 1 := by
    change f (fun a => (a : B) * 1) = 1
    simpa only [mul_one] using hf
  let T : B →L[ℂ] (B →L[ℂ] ℂ) :=
    (ContinuousLinearMap.compL ℂ B B ℂ φ).comp (ContinuousLinearMap.mul ℂ B).flip
  have he : ∀ d x, T d x = f (fun a => (a : B) * (x * d)) := fun _ _ => rfl
  apply finite_of_coefficient M hM hfaith φ h1 hz T he
  exact finite_of_compact_closed T
    (hc B hjust hss hprime hsoc hgap hcount hfront hfg M hM hfaith F hF f hf hz T he)
    (hr B hjust hss hprime hsoc hgap hcount hfront hfg M hM hfaith F hF f hf hz T he)

end OMA.R_dales_zelazko_conjecture_R4_H1_R1
