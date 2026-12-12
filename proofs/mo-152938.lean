import OMAStatements.S_mo_152938

/-!
# Disproof of the scaling-invariant local-to-global estimate

Source: https://mathoverflow.net/questions/152938
Credit: @mmexicann

On the open unit interval let T = a dx with a > 0. For degree and
dimension one the scaling factor is exactly one. Every ball of radius σ
has length at most 2σ. Thus the local estimate holds with H = 1 whenever
0 < σ < 1 / (2a), uniformly in the centre. But the total integral equals a.
Choosing a larger than the proposed constant gives a contradiction.
-/

noncomputable section

open Bundle Manifold MeasureTheory Filter Set OMA.S_mo_152938
open scoped ENNReal ContDiff Topology

namespace OMA.P_mo_152938

lemma vol_line : riemVol ℝ ℝ = volume := by
  simp [riemVol, Module.finrank_self, Real.volume_ball]

lemma noncompact : ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  intro h
  have he : Icc (0 : ℝ) 1 = Ioo 0 1 :=
    (closure_Ioo zero_ne_one).symm.trans h.isClosed.closure_eq
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  rw [he] at hz
  exact lt_irrefl _ hz.1

def dx (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x →ₗᵢ[ℝ] ℝ where
  toLinearMap := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap
  norm_map' _ := norm_tangentSpace_vectorSpace.symm

def form (a x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (a • (dx x).toContinuousLinearMap)

lemma form_smooth (a : ℝ) : SmoothFormOn (Ioo 0 1) (form a) := by
  intro V _ _ v hv
  apply contMDiffOn_iff_contDiffOn.2
  have h : ContDiffOn ℝ ∞ (fun x ↦ (v 0 x : ℝ)) V :=
    contMDiffOn_vectorSpace_iff_contDiffOn.1 (hv 0)
  exact contDiffOn_const.mul h

lemma form_norm {a : ℝ} (ha : 0 < a) (x : ℝ) : ‖form a x‖ₑ = ENNReal.ofReal a := by
  let : NontrivialTopology (TangentSpace 𝓘(ℝ, ℝ) x) := inferInstanceAs (NontrivialTopology ℝ)
  rw [← ofReal_norm, form, ContinuousAlternatingMap.norm_ofSubsingleton,
    norm_smul, LinearIsometry.norm_toContinuousLinearMap, mul_one, Real.norm_eq_abs,
    abs_of_pos ha]

lemma local_bound {a : ℝ} (ha : 0 < a) (x σ : ℝ) (hσ : 0 < σ)
    (hs : σ < 1 / (2 * a)) :
    (∫⁻ y in Ioo 0 1 ∩ {y | edist y x < ENNReal.ofReal σ}, ‖form a y‖ₑ ∂volume)
      < ENNReal.ofReal 1 := by
  have hsub : Ioo (0 : ℝ) 1 ∩ {y | edist y x < ENNReal.ofReal σ} ⊆ Metric.ball x σ := by
    intro y hy
    apply Metric.mem_ball.2
    apply (ENNReal.ofReal_lt_ofReal_iff hσ).1
    rw [← edist_dist]
    exact hy.2
  refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
  simp_rw [form_norm ha]
  rw [setLIntegral_const, Real.volume_ball, ← ENNReal.ofReal_mul ha.le,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  linarith [(lt_div_iff₀ (show 0 < 2 * a by positivity)).1 hs]

end OMA.P_mo_152938

open OMA.P_mo_152938

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152938.main) := by
  intro h
  have hfin : riemVol ℝ ℝ (Ioo 0 1) < ⊤ := by
    rw [vol_line, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := h ℝ ℝ (Ioo 0 1) isOpen_Ioo noncompact hfin 1 1 zero_lt_one
  let a := |C| + 1
  have ha : 0 < a := by positivity
  have htotal := hC (form a) (form_smooth a) (by
    intro x _
    refine ⟨1 / (2 * a), by positivity, ?_⟩
    intro σ hσ hs
    simpa [Module.finrank_self, vol_line] using local_bound ha x σ hσ hs)
  rw [vol_line] at htotal
  simp_rw [form_norm ha] at htotal
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one] at htotal
  exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (show C ≤ a by
    dsimp [a]
    linarith [le_abs_self C]))) htotal

end
