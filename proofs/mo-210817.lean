import OMAStatements.S_mo_210817

-- Problem: Generalization of Pitt's theorem
-- Source: https://mathoverflow.net/questions/210817
-- Credit: @MMexicann

open MeasureTheory OMA.S_mo_210817
open scoped ENNReal

namespace Pitt210817

noncomputable section

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma phase_cont : Continuous phase := by
  unfold phase
  fun_prop

lemma amplitude {h : ℝ → ℝ} (hh : Continuous h) :
    MemLp (fun z => phase (h z)) ∞ volume :=
  memLp_top_of_bound (phase_cont.comp hh).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun _ => (phase_norm _).le)

def chirp (z : ℝ) : ℂ := phase (z^2/2)

def test : ℝ → ℂ := (Set.Icc (1 : ℝ) 2).indicator (fun y => phase (-(y^2/2)))

-- The three phases cancel their y-dependence before integration.
lemma cancellation (x : ℝ) :
    kernel chirp test x = (Set.Icc (1 : ℝ) 2).indicator (fun _ => chirp x) := by
  funext y
  by_cases h : y ∈ Set.Icc (1 : ℝ) 2
  · simp only [kernel, test, Set.indicator_of_mem h, chirp]
    rw [← phase_add, ← phase_add]
    congr 1
    ring
  · simp only [kernel, test, Set.indicator_of_notMem h, mul_zero]

lemma output : transform chirp test = chirp := by
  funext x
  rw [transform, cancellation, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc]
  norm_num

lemma integrable_test : Integrable test := by
  rw [test, integrable_indicator_iff measurableSet_Icc]
  exact (phase_cont.comp (show Continuous (fun y : ℝ => -(y^2/2)) by fun_prop)).integrableOn_Icc

lemma integrable_input {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    Integrable (density p b test) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hid : density p b test =
      (Set.Icc (1 : ℝ) 2).indicator (fun y => |y| ^ (b*p)) := by
    funext y
    by_cases h : y ∈ Set.Icc (1 : ℝ) 2
    · simp only [density, test, Set.indicator_of_mem h, phase_norm, Real.one_rpow, one_mul]
    · simp only [density, test, Set.indicator_of_notMem h, norm_zero,
        Real.zero_rpow hp0.ne', zero_mul]
  rw [hid, integrable_indicator_iff measurableSet_Icc]
  have hc : Continuous (fun y : ℝ => |y| ^ (b*p)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (mul_pos hb hp0).le)
  exact hc.integrableOn_Icc

lemma divergent_output {p q b : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hb : b < (p-1)/p) :
    ¬ Integrable (density q (1 - 1/p - 1/q - b) (transform chirp test)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := hp0.trans_le hpq
  have hs : -1 ≤ (1 - 1/p - 1/q - b) * q := by
    rw [sub_div, div_self hp0.ne'] at hb
    have h := mul_pos (sub_pos.mpr hb) hq
    linarith only [h, div_mul_cancel₀ (1 : ℝ) hq.ne']
  rw [output]
  intro hi
  apply not_integrableOn_Ioi_rpow_of_neg_one_le (a := 0) hs
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp only [density, chirp, phase_norm, Real.one_rpow, one_mul,
    abs_of_pos (show 0 < x from hx)]

lemma modulation (r : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    transform (character r) f x = character r x * transform 1 (character r * f) x := by
  rw [transform, transform, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  simp only [kernel, character, Pi.one_apply, Pi.mul_apply, mul_add, phase_add]
  ring

lemma char_cont (r : ℝ) : Continuous (character r) :=
  phase_cont.comp (show Continuous (fun z : ℝ => r*z) by fun_prop)

lemma char_norm (r x : ℝ) : ‖character r x‖ = 1 := phase_norm _

lemma kernel_int {f : ℝ → ℂ} (hf : Integrable f) (r x : ℝ) :
    Integrable (kernel (character r) f x) := by
  have hc : Continuous (fun y : ℝ => phase (-(x*y)) * character r (x+y)) :=
    (phase_cont.comp (show Continuous (fun y : ℝ => -(x*y)) by fun_prop)).mul
      ((char_cont r).comp (show Continuous (fun y : ℝ => x+y) by fun_prop))
  exact hf.bdd_mul (c := 1) hc.aestronglyMeasurable (Filter.Eventually.of_forall
    fun y => by simp only [norm_mul, phase_norm, char_norm, mul_one, le_refl])

lemma char_output_cont {f : ℝ → ℂ} (hf : Integrable f) (r : ℝ) :
    Continuous (transform (character r) f) := by
  refine continuous_of_dominated (F := kernel (character r) f)
    (fun x => (kernel_int hf r x).aestronglyMeasurable) ?_ hf.norm ?_
  · intro x
    exact Filter.Eventually.of_forall fun y => by
      simp only [kernel, norm_mul, phase_norm, char_norm, one_mul, le_refl]
  · refine Filter.Eventually.of_forall fun y => ?_
    exact ((phase_cont.comp (show Continuous (fun x : ℝ => -(x*y)) by fun_prop)).mul
      ((char_cont r).comp (show Continuous (fun x : ℝ => x+y) by fun_prop))).mul
        continuous_const

variable {n : ℕ} (a : Fin n → ℂ) (r : Fin n → ℝ)

lemma mix_transform {f : ℝ → ℂ} (hf : Integrable f) :
    transform (mixture a r) f =
      fun x => ∑ i, a i * transform (character (r i)) f x := by
  funext x
  have he : kernel (mixture a r) f x =
      fun y => ∑ i, a i * kernel (character (r i)) f x y := by
    funext y
    simp only [kernel, mixture, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold transform
  rw [he, integral_finsetSum _ (fun i _ => (kernel_int hf (r i) x).const_mul (a i))]
  simp only [integral_const_mul]

lemma mix_amplitude (ha : (∑ i, ‖a i‖) = 1) : MemLp (mixture a r) ∞ volume := by
  have hc : Continuous (mixture a r) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (char_cont (r i))
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x => ?_
  unfold mixture
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, char_norm, mul_one, ha, le_refl]

lemma mix_density {q d : ℝ} (hq : 1 ≤ q) (ha : (∑ i, ‖a i‖) = 1)
    {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    density q d (transform (mixture a r) f) x ≤
      ∑ i, ‖a i‖ * density q d (transform (character (r i)) f) x := by
  have hs : ‖transform (mixture a r) f x‖ ≤
      ∑ i, ‖a i‖ * ‖transform (character (r i)) f x‖ := by
    rw [mix_transform a r hf]
    simpa only [norm_mul] using norm_sum_le Finset.univ
      (fun i => a i * transform (character (r i)) f x)
  have hj := (convexOn_rpow hq).map_sum_le
    (p := fun i => ‖transform (character (r i)) f x‖)
    (fun i _ => norm_nonneg (a i)) ha (fun _ _ => norm_nonneg _)
  simp only [smul_eq_mul] at hj
  have h := mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow (norm_nonneg _) hs (zero_le_one.trans hq)).trans hj)
    (Real.rpow_nonneg (abs_nonneg x) (d*q))
  simpa only [density, Finset.sum_mul, mul_assoc] using h

lemma mix_bound {p q b K : ℝ} (hq : 1 ≤ q) (ha : (∑ i, ‖a i‖) = 1)
    (hP : PittBound p q b K 1) : PittBound p q b K (mixture a r) := by
  intro f hf hp
  let d := 1 - 1/p - 1/q - b
  let B := K * (∫ y, density p b f y) ^ (q/p)
  let F (i : Fin n) := density q d (transform (character (r i)) f)
  have hF : ∀ i, Integrable (F i) ∧ (∫ x, F i x) ≤ B := by
    intro i
    have hu : Integrable (character (r i) * f) := hf.bdd_mul (c := 1)
      (char_cont (r i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (char_norm _ _).le)
    have hv : density p b (character (r i) * f) = density p b f := by
      funext y
      simp only [density, Pi.mul_apply, norm_mul, char_norm, one_mul]
    have hw : F i = density q d (transform 1 (character (r i) * f)) := by
      funext x
      simp only [F, density, modulation, norm_mul, char_norm, one_mul]
    have ht := hP _ hu (by rw [hv]; exact hp)
    rw [hv] at ht
    rw [hw]
    exact ht
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => ‖a i‖ * F i x) :=
    fun i _ => (hF i).1.const_mul _
  have hs := integrable_finsetSum Finset.univ hi
  have ht : Integrable (density q d (transform (mixture a r) f)) := by
    apply hs.mono'
    · have hc : Continuous (transform (mixture a r) f) := by
        rw [mix_transform a r hf]
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul (char_output_cont hf (r i))
      exact ((hc.norm.measurable.pow_const q).mul
        (continuous_abs.measurable.pow_const (d*q))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have hn : 0 ≤ density q d (transform (mixture a r) f) x :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact mix_density a r hq ha hf x
  refine ⟨ht, (integral_mono ht hs (mix_density a r hq ha hf)).trans ?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ ≤ ∑ i, ‖a i‖ * B := Finset.sum_le_sum fun i _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF i).2 (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ha, one_mul]

end
end Pitt210817

open Pitt210817

theorem OMA.solution : type_of% @OMA.S_mo_210817.main := by
  intro p q b hp hpq hb hbp _
  constructor
  · refine ⟨chirp, test, amplitude (h := fun z => z^2/2) (by fun_prop), integrable_test,
      integrable_input hp hb, ?_, divergent_output hp hpq hbp⟩
    intro x
    rw [cancellation, integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.integrableOn_Icc
  · intro n a r ha
    exact ⟨mix_amplitude a r ha, fun _ => mix_bound a r (hp.le.trans hpq) ha⟩
