import OMAStatements.S_mo_484290

/-!
For the spatial estimate, decompose space by residues modulo a lattice whose spacing
is just greater than the covariance range. The field within any single residue
class is independent. A second copy of the field turns the sum of squared moments
over a product of classes into one mixed moment of sums of independent products.
This couples the variance and support estimates without counting Wick contractions.
-/

open MeasureTheory ProbabilityTheory Set OMA.S_mo_484290
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace Hermite484290

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {v : ℝ≥0}

lemma psi_neg (x : ℝ) : psi (-x) = - psi x := by simp [psi]

lemma psi_meas : Measurable psi := by unfold psi; fun_prop

lemma psi_sq (x : ℝ) : psi x ^ 2 = x^2 * Real.exp (-(x^2)) := by
  rw [psi, mul_pow, sq (Real.exp _), ← Real.exp_add, show -(x^2)/2 + -(x^2)/2 = -(x^2) by ring]

lemma psi_sq_le (x : ℝ) : psi x ^ 2 ≤ x^2 := by
  rw [psi_sq]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma psi_bound (x : ℝ) : |psi x| ≤ 1 := by
  have b : psi x ^ 2 ≤ 1 := by
    rw [psi_sq, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  nlinarith [sq_abs (psi x), abs_nonneg (psi x)]

lemma int_bound {f : Ω → ℝ} (m : AEStronglyMeasurable f P)
    {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f P := by
  exact (integrable_const C).mono' m (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact h x)

lemma pdf_scale (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (3*x^2 / (8*(v:ℝ))) =
      2 * gaussianPDFReal 0 (4*v) x := by
  have h : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  unfold gaussianPDFReal
  push_cast
  rw [show 2 * Real.pi * (4*(v:ℝ)) = 4 * (2 * Real.pi * (v:ℝ)) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
  rw [mul_assoc, ← Real.exp_add]
  have e : -(x-0)^2 / (2*(v:ℝ)) + 3*x^2 / (8*(v:ℝ)) =
      -(x-0)^2 / (2*(4*(v:ℝ))) := by field_simp; ring
  rw [e]
  field_simp

lemma exp_sq_le (hv : v ≠ 0) :
    (∫ x, Real.exp (psi x ^ 2 / (4*(v:ℝ))) ∂gaussianReal 0 v) ≤ 2 := by
  have h : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  rw [integral_gaussianReal_eq_integral_smul hv]
  calc
    _ ≤ ∫ x, 2 * gaussianPDFReal 0 (4*v) x := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le)
      · exact (integrable_gaussianPDFReal _ _).const_mul _
      · refine ae_of_all _ (fun x => ?_)
        dsimp only
        rw [smul_eq_mul, ← pdf_scale hv]
        apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg _ _ _)
        apply Real.exp_le_exp.mpr
        field_simp
        nlinarith [psi_sq_le x, sq_nonneg x]
    _ = 2 := by
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by positivity), mul_one]

lemma moment_scalar (n : ℕ) (hn : 0 < n) :
    (∫ x, |psi x|^(2*n) ∂gaussianReal 0 v) ≤ 2 * (4*(v:ℝ))^n * (n.factorial:ℝ) := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, psi, hn.ne']
  have h : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have he : Integrable (fun x => Real.exp (psi x ^ 2 / (4*(v:ℝ)))) (gaussianReal 0 v) := by
    have := psi_meas
    apply int_bound (C := Real.exp (1/(4*(v:ℝ)))) (by fun_prop)
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    gcongr
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (psi_bound x) 2
  calc
    _ ≤ ∫ x, Real.exp (psi x ^ 2 / (4*(v:ℝ))) * (4*(v:ℝ))^n * (n.factorial:ℝ)
          ∂gaussianReal 0 v := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) ((he.mul_const _).mul_const _)
      refine ae_of_all _ (fun x => ?_)
      dsimp only
      rw [pow_mul, sq_abs]
      have h' := Real.pow_div_factorial_le_exp _ (show 0 ≤ psi x ^ 2 / (4*(v:ℝ)) by positivity) n
      rw [div_pow] at h'
      field_simp at h'
      simpa only [mul_assoc, mul_comm, mul_left_comm] using h'
    _ ≤ _ := by
      rw [integral_mul_const, integral_mul_const]
      gcongr
      exact exp_sq_le hv


lemma prod_le_avg {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    |∏ i, a i| ≤ ∑ i, (m:ℝ)⁻¹ * |a i|^m := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin m => (m:ℝ)⁻¹) (fun i => |a i|^m) (by intros; positivity)
    (by simp [hm.ne']) (by intros; positivity)
  rw [Finset.abs_prod]
  convert h using 1
  apply Finset.prod_congr rfl
  intro i _
  exact (Real.pow_rpow_inv_natCast (abs_nonneg _) hm.ne').symm

lemma pointwise {n : ℕ} (hn : 0 < n) (X : Fin (2*n) → Ω → ℝ) (w : Fin (2*n) → ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 (w i)) P)
    (hw : ∀ i, w i ≤ v) :
    |hermiteMoment P X| ≤ (8 : ℝ)^n * n.factorial * (v : ℝ)^n := by
  let m := 2*n
  have hm : 0 < m := by unfold m; positivity
  let C := (8:ℝ)^n * n.factorial * (v:ℝ)^n
  have h1 (i) : Integrable (fun ω => (m:ℝ)⁻¹ * |psi (X i ω)|^m) P := by
    apply Integrable.const_mul
    apply int_bound (C := 1)
    · exact ((psi_meas.comp_aemeasurable (hX i).aemeasurable).norm.pow_const _).aestronglyMeasurable
    · intro ω
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (abs_nonneg _) (psi_bound _)
  have he (i) : (∫ ω, |psi (X i ω)|^m ∂P) ≤ C := by
    have := psi_meas
    rw [show (∫ ω, |psi (X i ω)|^m ∂P) = ∫ x, |psi x|^m ∂gaussianReal 0 (w i) from
      (hX i).integral_comp (f := fun x => |psi x|^m) (by fun_prop)]
    refine (moment_scalar n hn).trans ?_
    have h2 : (2:ℝ) ≤ 2^n := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
    calc
      _ ≤ 2^n * (4*(v:ℝ))^n * (n.factorial:ℝ) := by
        have hle : (w i:ℝ) ≤ (v:ℝ) := by exact_mod_cast hw i
        gcongr
      _ = C := by unfold C; rw [← mul_pow, ← mul_assoc, mul_pow]; norm_num; ring
  unfold hermiteMoment
  calc
    _ ≤ ∫ ω, |∏ i, psi (X i ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ∑ i, (m:ℝ)⁻¹ * |psi (X i ω)|^m ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (integrable_finsetSum _ (fun i _ => h1 i))
        (ae_of_all _ fun ω => prod_le_avg hm (fun i => psi (X i ω)))
    _ ≤ ∑ _ : Fin m, (m:ℝ)⁻¹ * C := by
      rw [integral_finsetSum _ (fun i _ => h1 i)]
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he i) (by positivity)
    _ = C := by simp [hm.ne']


lemma odd_block {ι : Type*} [Fintype ι] (X : Ω → ι → ℝ)
    (hX : HasGaussianLaw X P) (h0 : ∀ i, ∫ ω, X ω i ∂P = 0)
    (ho : Odd (Fintype.card ι)) : (∫ ω, ∏ i, psi (X ω i) ∂P) = 0 := by
  have hmean : ∫ ω, X ω ∂P = 0 := by
    funext i
    change (ContinuousLinearMap.proj (R := ℝ) i) (∫ ω, X ω ∂P) = 0
    rw [← ContinuousLinearMap.integral_comp_comm _ hX.integrable]
    exact h0 i
  have hs : P.map X = P.map (fun ω => -(X ω)) := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [hX.charFunDual_map_eq_fun, hX.fun_neg.charFunDual_map_eq_fun]
    simp only [map_neg, integral_neg, L.integral_comp_comm hX.integrable, hmean, map_zero, neg_zero]
    rw [show (fun ω => -L (X ω)) = -(fun ω => L (X ω)) by rfl, variance_neg]
  let g := fun y : ι → ℝ => ∏ i, psi (y i)
  have hg : Measurable g := by
    have := psi_meas
    unfold g
    fun_prop
  have e : (∫ ω, g (X ω) ∂P) = ∫ ω, g (-(X ω)) ∂P := by
    rw [← integral_map hX.aemeasurable hg.aestronglyMeasurable, hs,
      integral_map hX.fun_neg.aemeasurable hg.aestronglyMeasurable]
  have en (x : ι → ℝ) : g (-x) = -g x := by
    simp [g, psi_neg, Finset.prod_neg, ho.neg_one_pow]
  simp only [en, integral_neg] at e
  exact eq_zero_of_neg_eq e.symm

lemma decorrelation {n : ℕ} (X : Fin (2*n) → Ω → ℝ)
    (hX : HasGaussianLaw (fun ω i => X i ω) P)
    (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (s : Finset (Fin (2*n))) (ho : Odd s.card)
    (hind : IndepFun (fun ω (i : s) => X i ω) (fun ω (i : ↥(sᶜ)) => X i ω) P) :
    hermiteMoment P X = 0 := by
  classical
  let L : (Fin (2*n) → ℝ) →L[ℝ] (s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val
  let R : (Fin (2*n) → ℝ) →L[ℝ] (↥(sᶜ) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.val
  let a := fun ω (i : s) => X i ω
  let b := fun ω (i : ↥(sᶜ)) => X i ω
  let f := fun u : s → ℝ => ∏ i, psi (u i)
  let g := fun u : ↥(sᶜ) → ℝ => ∏ i, psi (u i)
  have ga : HasGaussianLaw a P := hX.map L
  have gb : HasGaussianLaw b P := hX.map R
  have hp := psi_meas
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have ez := odd_block a ga (fun i => h0 i.val) (by simpa using ho)
  have he : (fun ω => ∏ i, psi (X i ω)) = (f ∘ a) * (g ∘ b) := by
    funext ω
    rw [← Finset.prod_mul_prod_compl s,
      Finset.prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl),
      Finset.prod_subtype (sᶜ) (p := fun i => i ∈ sᶜ) (fun _ => Iff.rfl)]
    rfl
  unfold hermiteMoment
  rw [he, hind.integral_comp_mul_comp ga.aemeasurable gb.aemeasurable
    hf.aestronglyMeasurable hg.aestronglyMeasurable]
  exact mul_eq_zero_of_left ez _


lemma lower_small (h : 0 < v) (hv : (v:ℝ) ≤ 1/4) :
    (v:ℝ) / 2 ≤ hermiteMoment (gaussianReal 0 (4*v)) (fun _ : Fin 2 => id) := by
  have hp : (0 : ℝ) < v := by exact_mod_cast h
  have hx : (∫ x, x^2 ∂gaussianReal 0 v) = (v : ℝ) := by
    have e := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at e
    simpa using e
  have he := psi_meas
  unfold hermiteMoment
  simp only [Fin.prod_univ_two, id_eq, ← sq]
  rw [← hx, ← integral_div, integral_gaussianReal_eq_integral_smul h.ne',
    integral_gaussianReal_eq_integral_smul (v := 4*v) (by positivity)]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))
  · apply (integrable_gaussianPDFReal 0 (4*v)).mono' (by fun_prop)
    refine ae_of_all _ (fun x => ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
      (by simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (psi_bound x) 2)
  · refine ae_of_all _ (fun x => ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, psi_sq]
    have eq := pdf_scale h.ne' x
    rw [show gaussianPDFReal 0 (4*v) x =
        gaussianPDFReal 0 v x * Real.exp (3*x^2 / (8*(v:ℝ))) / 2 by rw [eq]; ring]
    have m : 0 ≤ 3*x^2 / (8*(v:ℝ)) + -(x^2) := by
      rw [← sub_eq_add_neg, sub_nonneg]
      apply (le_div_iff₀ (by positivity : 0 < 8 * (v:ℝ))).mpr
      nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg x), sq_nonneg x]
    have hm := Real.one_le_exp_iff.mpr m
    rw [Real.exp_add] at hm
    nlinarith only [mul_le_mul_of_nonneg_left hm
      (mul_nonneg (gaussianPDFReal_nonneg 0 v x) (sq_nonneg x))]

lemma obstruction (C δ : ℝ) (hd : 0 < δ) :
    ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ) < δ ∧
      C * (v : ℝ)^2 < hermiteMoment (gaussianReal 0 v) (fun _ : Fin 2 => id) := by
  let a := min (min (δ/4) (1/4)) (1 / (32*(|C|+1)))
  obtain ⟨b,hb,hba⟩ := exists_between (by unfold a; positivity : 0 < a)
  let w : ℝ≥0 := ⟨b, hb.le⟩
  have hw : 0 < w := hb
  obtain ⟨hl, h3⟩ := lt_min_iff.mp hba
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hl
  refine ⟨4*w, by positivity, ?_, lt_of_lt_of_le ?_ (lower_small hw h2.le)⟩
  · push_cast
    change 4*b < δ
    linarith
  · push_cast
    change C * (4*b)^2 < b/2
    have hm : 32*C*b < 1 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 32 * (|C|+1))).mp h3
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hb.le]
    nlinarith only [mul_lt_mul_of_pos_right hm hb]


lemma sym_exp (t x : ℝ) :
    Real.exp (t * psi x) + Real.exp (t * psi (-x)) ≤
      Real.exp (t*x) + Real.exp ((-t)*x) := by
  let a := Real.exp (-(x^2) / 2)
  have ha : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h (z : ℝ) : Real.exp (a*z) ≤ a * Real.exp z + (1-a) := by
    simpa only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] using
      convexOn_exp.2 (mem_univ z) (mem_univ 0) (Real.exp_pos (-(x^2) / 2)).le
        (sub_nonneg.mpr ha) (show a + (1-a) = 1 by ring)
  have h2 : 2 ≤ Real.exp (t*x) + Real.exp ((-t)*x) := by
    linarith [Real.add_one_le_exp (t*x), Real.add_one_le_exp ((-t)*x)]
  rw [psi_neg, show t * psi x = a*(t*x) by unfold psi a; ring,
    show t * -psi x = a*((-t)*x) by unfold psi a; ring]
  nlinarith only [h (t*x), h ((-t)*x), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h2)]

lemma mgf_psi_real (v : ℝ≥0) (t : ℝ) :
    (∫ x, Real.exp (t * psi x) ∂gaussianReal 0 v) ≤ Real.exp ((v:ℝ) * t^2 / 2) := by
  let G := gaussianReal 0 v
  let f := fun x => Real.exp (t * psi x)
  have hp := psi_meas
  have hf : Integrable f G := by
    unfold f
    apply int_bound (C := Real.exp |t|) (by fun_prop)
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (psi_bound x)
  have hm : G.map (fun x => -x) = G := by simp [G, gaussianReal_map_neg]
  have hn : Integrable (fun x => f (-x)) G := by
    have e : Integrable f (G.map (fun x => -x)) := by rwa [hm]
    exact e.comp_measurable (by fun_prop)
  have hh : (∫ x, f (-x) ∂G) = ∫ x, f x ∂G := by
    have hf' : Measurable f := by unfold f; fun_prop
    rw [← integral_map (φ := fun x => -x) (by fun_prop) hf'.aestronglyMeasurable, hm]
  have hs := integral_mono (hf.add hn)
    ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))) (sym_exp t)
  simp only [Pi.add_apply] at hs
  rw [integral_add hf hn, hh,
    integral_add (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)] at hs
  have e (s : ℝ) : (∫ x, Real.exp (s*x) ∂G) = Real.exp ((v:ℝ) * s^2 / 2) := by
    change mgf id (gaussianReal 0 v) s = _
    simp [mgf_id_gaussianReal]
  rw [e, e, neg_sq] at hs
  change (∫ x, f x ∂G) ≤ _
  linarith

omit [IsProbabilityMeasure P] in
lemma mgf_psi {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) P) (t : ℝ) :
    (∫ ω, Real.exp (t * psi (X ω)) ∂P) ≤ Real.exp ((v:ℝ)*t^2/2) := by
  have hp := psi_meas
  exact (hX.integral_comp (f := fun x => Real.exp (t * psi x)) (by fun_prop)).le.trans
    (mgf_psi_real v t)


lemma avg_exp_bound (a : ℝ) {N : ℝ} (hN : 1 ≤ N) :
    Real.exp (a / N) ≤ 1 + (1/N) * Real.exp a := by
  have hn : 0 < N := by linarith
  have hm : 0 ≤ 1 - 1/N := sub_nonneg.mpr (div_le_one hn |>.mpr hN)
  have hc := convexOn_exp.2 (mem_univ a) (mem_univ (0 : ℝ))
    (show 0 ≤ 1/N by positivity) hm (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one, one_div, inv_mul_eq_div] at hc
  rw [one_div, inv_mul_eq_div]
  linarith [inv_nonneg.mpr hn.le]

def weight (v : ℝ≥0) (N : ℝ) (x : ℝ) := Real.exp ((psi x)^2 / (4*(v:ℝ)) / N)

omit [IsProbabilityMeasure P] in
lemma mean_weight {N : ℝ} (hn : 1 ≤ N) (hv : v ≠ 0)
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 v) P) :
    (∫ ω, weight v N (X ω) ∂P) ≤ 1 + 2/N := by
  have hm := psi_meas
  have hp : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have he : Integrable (fun x => Real.exp (psi x ^ 2 / (4*(v:ℝ)))) (gaussianReal 0 v) := by
    apply int_bound (C := Real.exp (1/(4*(v:ℝ)))) (by fun_prop)
    intro x
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    gcongr
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (psi_bound x) 2
  have hw : Measurable (weight v N) := by unfold weight; fun_prop
  refine (hX.integral_comp hw.aestronglyMeasurable).le.trans ?_
  calc
    _ ≤ ∫ x, 1 + (1/N) * Real.exp (psi x ^ 2 / (4*(v:ℝ))) ∂gaussianReal 0 v :=
      integral_mono_of_nonneg (ae_of_all _ (fun x => (Real.exp_pos _).le))
        ((integrable_const _).add (he.const_mul _))
        (ae_of_all _ (fun x => avg_exp_bound _ hn))
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (he.const_mul _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      have hN : 0 < N := by linarith
      rw [show 2/N = (1/N)*2 by ring]
      gcongr
      exact exp_sq_le hv


variable {β : Type*} [Fintype β]

def row (X : β → Ω → ℝ) (w z : Ω) : ℝ := ∑ j, psi (X j w) * psi (X j z)

omit [MeasurableSpace Ω] in
lemma row_abs (X : β → Ω → ℝ) (w z : Ω) :
    |row X w z| ≤ (Fintype.card β:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (show ∀ j ∈ (Finset.univ : Finset β), |psi (X j w) * psi (X j z)| ≤ (1:ℝ) from
      fun j _ => by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (psi_bound _)).trans (psi_bound _))

lemma row_exp (hv : v ≠ 0) {X : β → Ω → ℝ}
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) P)
    (hi : iIndepFun X P) (r : ℝ) (hr : r^2 = 1) (hc : 0 < Fintype.card β) :
    (∫ z, ∫ w, Real.exp (r * row X w z / (2*(v:ℝ)*Real.sqrt (Fintype.card β))) ∂P ∂P)
      ≤ Real.exp 2 := by
  let N := (Fintype.card β : ℝ)
  let c := 2*(v:ℝ)*Real.sqrt N
  have hn : 1 ≤ N := by unfold N; exact_mod_cast hc
  have hn' : 0 < N := by linarith
  have hp : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have hm := psi_meas
  have mx (j) := (hX j).aemeasurable
  have hw : Measurable (weight v N) := by unfold weight; fun_prop
  have bound (z : Ω) : (∫ w, Real.exp (r * row X w z / c) ∂P) ≤
      ∏ j, weight v N (X j z) := by
    let a (j) := r * psi (X j z) / c
    let f (j : β) (x : ℝ) := Real.exp (a j * psi x)
    have h (w) : Real.exp (r * row X w z / c) = ∏ j, f j (X j w) := by
      unfold f a row
      rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [h]
    rw [hi.integral_fun_prod_comp (f := f) mx (by intro j; unfold f; fun_prop)]
    apply Finset.prod_le_prod₀ (by intros; exact integral_nonneg (fun _ => (Real.exp_pos _).le))
    intro j _
    refine (mgf_psi (hX j) (a j)).trans ?_
    unfold weight
    apply Real.exp_le_exp.mpr
    dsimp [a, c]
    rw [div_pow, mul_pow, hr, mul_pow, Real.sq_sqrt hn'.le]
    field_simp
    nlinarith [sq_nonneg (psi (X j z))]
  have hin : Integrable (fun z => ∏ j, weight v N (X j z)) P := by
    apply int_bound (C := ∏ _ : β, Real.exp ((1/(4*(v:ℝ)))/N)) (Finset.aestronglyMeasurable_fun_prod _ fun j _ =>
      (hw.comp_aemeasurable (mx j)).aestronglyMeasurable)
    intro z
    unfold weight
    simp only [Function.comp_apply]
    rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))]
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro j _
    apply Real.exp_le_exp.mpr
    gcongr
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (psi_bound (X j z)) 2
  calc
    _ ≤ ∫ z, ∏ j, weight v N (X j z) ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun _ =>
        integral_nonneg (fun _ => (Real.exp_pos _).le)) hin (ae_of_all _ bound)
    _ = ∏ j, ∫ z, weight v N (X j z) ∂P :=
      hi.integral_fun_prod_comp (f := fun _ => weight v N) mx (fun _ => hw.aestronglyMeasurable)
    _ ≤ ∏ _ : β, Real.exp (2/N) := by
      apply Finset.prod_le_prod₀ (by intros; exact integral_nonneg (fun _ => (Real.exp_pos _).le))
      intro j _
      refine (mean_weight hn hv (hX j)).trans ?_
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp 2 := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      change Real.exp (N * (2/N)) = _
      field_simp


lemma exp_pow_bound (x : ℝ) (m : ℕ) :
    |x|^m ≤ Real.exp ((m:ℝ)*x) + Real.exp (-((m:ℝ)*x)) := by
  have b : |x|^m ≤ Real.exp ((m:ℝ)*|x|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at b ⊢
    exact b.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_nonpos h, mul_neg] at b
    rw [abs_of_nonpos h]
    exact b.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

omit [IsProbabilityMeasure P] in
lemma norm_prod_mgf {m : ℕ} (hm : 0 < m) (g : Fin m → Ω → ℝ)
    (h : ∀ i r, r^2 = (1:ℝ) →
      Integrable (fun p => Real.exp (r * ((m:ℝ)*g i p))) P ∧
      (∫ p, Real.exp (r * ((m:ℝ)*g i p)) ∂P) ≤ Real.exp 2) :
    (∫ p, ∏ i, g i p ∂P) ≤ 2 * Real.exp 2 := by
  let f (i) (p) := (m:ℝ)⁻¹ *
    (Real.exp ((m:ℝ)*g i p) + Real.exp (-((m:ℝ)*g i p)))
  have hp (i) := h i 1 (by norm_num)
  have hn (i) := h i (-1) (by norm_num)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  have hi (i) : Integrable (f i) P :=
    (((hp i).1).add ((hn i).1)).const_mul _
  calc
    _ ≤ ∫ p, |∏ i, g i p| ∂P := (le_abs_self _).trans abs_integral_le_integral_abs
    _ ≤ ∫ p, ∑ i, f i p ∂P := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _))
        (integrable_finsetSum _ (fun i _ => hi i))
      refine ae_of_all _ (fun p => (prod_le_avg hm (fun i => g i p)).trans ?_)
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (exp_pow_bound _ _) (by positivity))
    _ ≤ ∑ _ : Fin m, (m:ℝ)⁻¹ * (2 * Real.exp 2) := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [integral_const_mul, integral_add (hp i).1 (hn i).1, two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hp i).2 (hn i).2) (by positivity)
    _ = _ := by simp [hm.ne']



omit [IsProbabilityMeasure P] in
lemma pair_meas {X : Ω → ℝ} (h : AEMeasurable X P) :
    AEStronglyMeasurable (fun p => psi (X p.1) * psi (X p.2)) (P.prod P) :=
  ((psi_meas.comp_aemeasurable h.comp_fst).mul
    (psi_meas.comp_aemeasurable h.comp_snd)).aestronglyMeasurable

lemma row_mgf (hv : v ≠ 0) {X : β → Ω → ℝ}
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 v) P)
    (hi : iIndepFun X P) (r : ℝ) (hr : r^2 = 1) (hc : 0 < Fintype.card β) :
    let k := r / (2*(v:ℝ)*Real.sqrt (Fintype.card β))
    Integrable (fun p => Real.exp (k * row X p.1 p.2)) (P.prod P) ∧
    (∫ p, Real.exp (k * row X p.1 p.2) ∂P.prod P) ≤ Real.exp 2 := by
  intro k
  have hm : AEMeasurable (fun p => row X p.1 p.2) (P.prod P) :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ
      (fun j _ => pair_meas (hX j).aemeasurable)).aemeasurable
  have hint : Integrable (fun p => Real.exp (k * row X p.1 p.2)) (P.prod P) := by
    apply int_bound (C := Real.exp (|k| * (Fintype.card β:ℝ))) (by fun_prop)
    intro p
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (row_abs X _ _) (abs_nonneg _)
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  simpa only [k, div_mul_eq_mul_div] using row_exp hv hX hi r hr hc

lemma rows_to_powers {m : ℕ}
    {B : Type*} (X : Fin m → B → Ω → ℝ) (s : Fin m → Finset B)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal 0 v) P) :
    (∑ j ∈ Fintype.piFinset s, hermiteMoment P (fun i => X i (j i)) ^ 2) =
    ∫ p, ∏ i, row (fun j : s i => X i j) p.1 p.2 ∂P.prod P := by
  let f := fun (i : Fin m) (j : B) (p : Ω × Ω) => psi (X i j p.1) * psi (X i j p.2)
  have he (p : Ω × Ω) : (∏ i, row (fun j : s i => X i j) p.1 p.2) =
      ∑ j ∈ Fintype.piFinset s, ∏ i, f i (j i) p := by
    rw [← Finset.prod_univ_sum s (fun i j => f i j p)]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact (Finset.sum_subtype (s i) (p := fun j => j ∈ s i) (fun _ => Iff.rfl)
      (fun j => f i j p)).symm
  have hint (j : Fin m → B) : Integrable (fun p => ∏ i, f i (j i) p) (P.prod P) := by
    apply int_bound (C := 1) (Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      pair_meas (hX i (j i)).aemeasurable)
    intro p
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
    intro i _
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (psi_bound _)).trans (psi_bound _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => hint j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold f hermiteMoment
  simp only [Finset.prod_mul_distrib]
  rw [sq]
  exact (integral_prod_mul (μ := P) (ν := P) (fun w => ∏ i, psi (X i (j i) w))
    (fun z => ∏ i, psi (X i (j i) z))).symm


set_option maxHeartbeats 600000 in
/-- The different rows can be arbitrarily dependent. Only each row separately
needs independent coordinates. -/
lemma finite_bound {m : ℕ} (hm : 0 < m) (hv : v ≠ 0)
    {B : Type*} (X : Fin m → B → Ω → ℝ) (s : Fin m → Finset B)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal 0 v) P)
    (hi : ∀ i, iIndepFun (fun j : s i => X i j) P) :
    (∑ j ∈ Fintype.piFinset s, hermiteMoment P (fun i => X i (j i)) ^ 2) ≤
      (2 * Real.exp 2 * ((m:ℝ) * (2*(v:ℝ)))^m) * ∏ i, Real.sqrt (s i).card := by
  by_cases h : ∀ i, 0 < (s i).card
  · have hp : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    let Y := fun (i : Fin m) (j : s i) => X i j
    let N := fun i => (Fintype.card (s i) : ℝ)
    let g := fun i (p : Ω × Ω) => row (Y i) p.1 p.2 /
      ((m:ℝ) * (2*(v:ℝ)*Real.sqrt (N i)))
    have hn (i) : 0 < N i := by simpa [N] using h i
    have hg := norm_prod_mgf (P := P.prod P) hm g (by
      intro i r hr
      have e (p : Ω × Ω) : r * ((m:ℝ)*g i p) =
          r / (2*(v:ℝ)*Real.sqrt (N i)) * row (Y i) p.1 p.2 := by
        unfold g
        have := hn i
        field_simp
      simp_rw [e]
      exact row_mgf hv (X := Y i) (fun j => hX i j) (hi i) r hr
        (by simpa using h i))
    have he (p : Ω × Ω) : (∏ i, row (Y i) p.1 p.2) =
        (∏ i, g i p) * (((m:ℝ) * (2*(v:ℝ)))^m * ∏ i, Real.sqrt (s i).card) := by
      rw [show ((m:ℝ) * (2*(v:ℝ)))^m = ∏ _ : Fin m, ((m:ℝ) * (2*(v:ℝ))) by simp,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      unfold g
      have hi' : 0 < ((s i).card:ℝ) := by exact_mod_cast h i
      simp only [N, Fintype.card_coe]
      field_simp
    rw [rows_to_powers X s hX]
    change (∫ p, ∏ i, row (Y i) p.1 p.2 ∂P.prod P) ≤ _
    simp_rw [he]
    rw [integral_mul_const, mul_assoc (2 * Real.exp 2)]
    exact mul_le_mul_of_nonneg_right hg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)))
  · push Not at h
    obtain ⟨i,hi'⟩ := h
    have he : Fintype.piFinset s = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun f hf => ?_)
      have hp := Finset.card_pos.mpr ⟨_, Fintype.mem_piFinset.mp hf i⟩
      exact hi'.not_gt hp
    rw [he, Finset.sum_empty]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))


open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
  [(volume : Measure E).IsAddLeftInvariant]

def cells (a : β → E) (Q W : Set E) (x : E) :=
  Finset.univ.filter (fun j => x ∈ Q ∧ a j + x ∈ W)

def covers (a : β → E) (Q W : Set E) : Prop :=
  ∀ x ∈ W, ∃! j, x - a j ∈ Q

lemma periodize {a : β → E} {Q W : Set E} (hQ : MeasurableSet Q)
    (hW : MeasurableSet W) (hc : covers a Q W) {F : E → ℝ}
    (hi : IntegrableOn F W) :
    (∫ x in W, F x) = ∫ z, ∑ j ∈ cells a Q W z, F (a j + z) := by
  let T (j) := W ∩ (fun x => x - a j) ⁻¹' Q
  have ht (j) : MeasurableSet (T j) := hW.inter ((measurable_id.sub_const _ ) hQ)
  let f (j : β) := (T j).indicator F
  have hf (j) : Integrable (f j) :=
    (hi.mono_set (show T j ⊆ W from inter_subset_left)).integrable_indicator (ht j)
  have he (x : E) : W.indicator F x = ∑ j, f j x := by
    by_cases hx : x ∈ W
    · obtain ⟨j,hj,huni⟩ := hc x hx
      rw [indicator_of_mem hx, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · exact (indicator_of_mem (show x ∈ T j from ⟨hx,hj⟩) F).symm
      · intro k _ hne
        exact indicator_of_notMem (show x ∉ T k from fun h => hne (huni k h.2)) _
    · rw [indicator_of_notMem hx]
      exact (Finset.sum_eq_zero (fun j _ =>
        indicator_of_notMem (show x ∉ T j from fun h => hx h.1) F)).symm
  have hshift (j) : Integrable (fun z => f j (a j + z)) :=
    ((measurePreserving_add_left volume (a j)).integrable_comp (hf j).aestronglyMeasurable).mpr (hf j)
  rw [← integral_indicator hW, show W.indicator F = fun x => ∑ j, f j x from funext he]
  rw [integral_finsetSum _ (fun j _ => hf j)]
  calc
    _ = ∑ j, ∫ z, f j (a j + z) := Finset.sum_congr rfl (fun j _ =>
      (integral_add_left_eq_self (f j) (a j)).symm)
    _ = ∫ z, ∑ j, f j (a j + z) :=
      (integral_finsetSum _ (fun j _ => hshift j)).symm
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ (fun z => ?_))
      dsimp only [cells]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [f, T, indicator_apply, mem_inter_iff, mem_preimage, add_sub_cancel_left,
        and_comm]

omit [Fintype β] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant] in
lemma covers_pi {a : β → E} {Q W : Set E} (hc : covers a Q W) (m : ℕ) :
    covers (fun i : Fin m → β => (fun k => a (i k)))
      (univ.pi (fun _ => Q)) (univ.pi (fun _ => W)) := by
  intro x hx
  choose i hi hu using fun k => hc (x k) (hx k (mem_univ _))
  exact ⟨i, fun k _ => hi k, fun j hj => funext (fun k => hu k (j k) (hj k (mem_univ _)))⟩

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant] in
lemma cells_pi (a : β → E) (Q W : Set E) {m : ℕ} (x : Fin m → E) :
    cells (fun i : Fin m → β => (fun k => a (i k))) (univ.pi (fun _ => Q))
      (univ.pi (fun _ => W)) x = Fintype.piFinset (fun k => cells a Q W (x k)) := by
  ext i
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    mem_pi, mem_univ, forall_const, Pi.add_apply]
  exact forall_and.symm


/-- The expected number of points in a residue class integrates to the volume of W. -/
lemma sqrt_count {a : β → E} {Q W : Set E} (hQ : MeasurableSet Q)
    (hW : MeasurableSet W) (hc : covers a Q W)
    (qf : volume Q ≠ ∞) (wf : volume W ≠ ∞) (qp : 0 < volume.real Q) :
    Integrable (fun z => Real.sqrt (cells a Q W z).card) ∧
    (∫ z, Real.sqrt (cells a Q W z).card)^2 ≤ volume.real Q * volume.real W := by
  let c := fun z => ((cells a Q W z).card : ℝ)
  let r := fun z => Real.sqrt (c z)
  have hc0 (x) : 0 ≤ c x := Nat.cast_nonneg _
  have cm : Measurable c := by
    have e (z) : c z = ∑ j : β, if z ∈ Q ∧ a j + z ∈ W then (1:ℝ) else 0 :=
      (Finset.sum_boole _ _).symm
    rw [show c = _ from funext e]
    apply Finset.measurable_fun_sum
    intro j _
    apply Measurable.ite _ measurable_const measurable_const
    exact hQ.inter ((measurable_id.const_add (a j)) hW)
  have c0 (x) (hx : x ∉ Q) : c x = 0 := by simp [c, cells, hx]
  have cb (x) : c x ≤ (Fintype.card β : ℝ) := by
    unfold c
    exact_mod_cast Finset.card_le_univ _
  have ci : Integrable c := by
    have b : Integrable (Q.indicator (fun _ => (Fintype.card β:ℝ))) :=
      (integrableOn_const qf).integrable_indicator hQ
    refine b.mono' cm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hc0 _)]
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
      exact cb z
    · rw [indicator_of_notMem hz, c0 _ hz]
  have ri : Integrable r := by
    have b : Integrable (Q.indicator (fun _ => Real.sqrt (Fintype.card β))) :=
      (integrableOn_const qf).integrable_indicator hQ
    refine b.mono' cm.sqrt.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz]
      exact Real.sqrt_le_sqrt (cb z)
    · rw [indicator_of_notMem hz]
      simp [c0 _ hz]
  have eq : (∫ z, c z) = volume.real W := by
    have e := periodize hQ hW hc (integrableOn_const (C := (1:ℝ)) wf)
    simpa [c] using e.symm
  let b := ∫ z, r z
  let q := volume.real Q
  have chi : Integrable (Q.indicator (1 : E → ℝ)) :=
    (integrableOn_const (C := (1:ℝ)) qf).integrable_indicator hQ
  have e : (∫ z, (2*b*q)*r z) ≤
      ∫ z, q^2*c z + b^2 * Q.indicator (1 : E → ℝ) z := by
    apply integral_mono (ri.const_mul _) ((ci.const_mul _).add (chi.const_mul _))
    intro z
    dsimp only [Pi.add_apply, r]
    by_cases hz : z ∈ Q
    · rw [indicator_of_mem hz, Pi.one_apply]
      nlinarith only [sq_nonneg (q * Real.sqrt (c z) - b),
        congrArg (fun x => q^2*x) (Real.sq_sqrt (hc0 z))]
    · simp [c0 _ hz, indicator_of_notMem hz]
  rw [integral_const_mul, integral_add (ci.const_mul _) (chi.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator_one hQ, eq] at e
  refine ⟨ri, ?_⟩
  change b^2 ≤ q * volume.real W
  change 2*b*q*b ≤ q^2*volume.real W + b^2*q at e
  apply le_of_mul_le_mul_left _ (show 0 < q from qp)
  linarith


/-- A lattice with the required separation and uniformly bounded covolume.
Only a finite box of its points is needed, by compactness. -/
lemma lattice {d : ℕ} {W : Set (Space d)} (hW : IsCompact W) :
    ∃ (s : Finset (Fin d → ℤ)) (a : s → Space d) (Q : Set (Space d)),
      MeasurableSet Q ∧ volume Q ≠ ∞ ∧ 0 < volume.real Q ∧ volume.real Q ≤ Real.exp 1 ∧
      covers a Q W ∧ ∀ i j, i ≠ j → ∃ k, 1 < |a i k - a j k| := by
  let t := 1 / ((d:ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  let L := t + 1
  have hl : 1 < L := by unfold L; linarith
  have lp : 0 < L := by linarith
  let Q : Set (Space d) := univ.pi (fun _ => Ico (0:ℝ) L)
  have qm : MeasurableSet Q := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)
  have qv : volume Q = ENNReal.ofReal L ^ d := by
    unfold Q
    rw [volume_pi_pi]
    simp [Real.volume_Ico]
  have qr : volume.real Q = L ^ d := by
    rw [Measure.real, qv, ENNReal.toReal_pow, ENNReal.toReal_ofReal lp.le]
  have qu : L ^ d ≤ Real.exp 1 := by
    refine (pow_le_pow_left₀ lp.le (Real.add_one_le_exp t) d).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    unfold t
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨C,hC⟩ := hW.exists_bound_of_continuousOn continuousOn_id
  let s := Fintype.piFinset (fun _ : Fin d => Finset.Icc ⌊-C/L⌋ ⌊C/L⌋)
  let a (j : s) : Space d := fun k => L * (j.val k:ℝ)
  have hf (x : Space d) (j : s) :
      x - a j ∈ Q ↔ ∀ k, ⌊x k/L⌋ = j.val k := by
    simp only [Q, mem_pi, mem_univ, forall_const, Pi.sub_apply, a, mem_Ico,
      Int.floor_eq_iff, le_div_iff₀ lp, div_lt_iff₀ lp]
    refine forall_congr' (fun k => ?_)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨s,a,Q,qm,?_,by rw [qr]; positivity,qr.le.trans qu,?_,?_⟩
  · rw [qv]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  · intro x hx
    let j (k : Fin d) := ⌊x k/L⌋
    have hj : j ∈ s := by
      refine Fintype.mem_piFinset.mpr (fun k => Finset.mem_Icc.mpr ?_)
      have b : |x k| ≤ C := (norm_le_pi_norm x k).trans (hC x hx)
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp b).1 lp.le),
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp b).2 lp.le)⟩
    exact ⟨⟨j,hj⟩, (hf _ _).mpr (fun _ => rfl), fun i hi =>
      Subtype.ext (funext fun k => ((hf x i).mp hi k).symm)⟩
  · intro i j hij
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (show i.val ≠ j.val from hij ∘ Subtype.ext)
    refine ⟨k, ?_⟩
    simp only [a]
    rcases lt_or_gt_of_ne hk with h|h
    · have h' : (i.val k:ℝ) + 1 ≤ j.val k := by exact_mod_cast Int.add_one_le_of_lt h
      exact lt_of_lt_of_le (by nlinarith : 1 < -(L * (i.val k:ℝ) - L * (j.val k:ℝ)))
        (neg_le_abs _)
    · have h' : (j.val k:ℝ) + 1 ≤ i.val k := by exact_mod_cast Int.add_one_le_of_lt h
      exact lt_of_lt_of_le (by nlinarith : 1 < L * (i.val k:ℝ) - L * (j.val k:ℝ))
        (le_abs_self _)


omit [IsProbabilityMeasure P] in
lemma separated_independent {d : ℕ} {Z : Space d → Ω → ℝ} {f : Space d → ℝ}
    (hZ : GaussianField P Z v f)
    {B : Type} {a : B → Space d}
    (sep : ∀ i j, i ≠ j → ∃ k, 1 < |a i k - a j k|) (s : Finset B) (z : Space d) :
    iIndepFun (fun j : s => Z (a j + z)) P := by
  apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero
  · exact hZ.2.1 s (fun j => a j + z)
  intro i j hij
  rw [hZ.2.2.1, add_sub_add_right_eq_sub]
  exact hZ.2.2.2.2 _ (sep i j (fun e => hij (Subtype.ext e)))

set_option maxHeartbeats 600000 in
lemma residue_bound {m d : ℕ} (hm : 0 < m) (hv : v ≠ 0)
    {Z : Space d → Ω → ℝ} {f : Space d → ℝ} (hZ : GaussianField P Z v f)
    {B : Type} [Fintype B] {a : B → Space d} {Q W : Set (Space d)}
    (mq : MeasurableSet Q) (qf : volume Q ≠ ∞) (qp : 0 < volume.real Q)
    (hc : covers a Q W) (sep : ∀ i j, i ≠ j → ∃ k, 1 < |a i k - a j k|)
    (hW : IsCompact W) :
    (∫ x : Fin m → Space d in univ.pi (fun _ => W),
      hermiteMoment P (fun i => Z (x i)) ^ 2) ≤
      (2 * Real.exp 2 * ((m:ℝ) * (2*(v:ℝ)))^m) * (∫ z, Real.sqrt (cells a Q W z).card)^m := by
  let F (x : Fin m → Space d) := hermiteMoment P (fun i => Z (x i)) ^ 2
  let r (z) := Real.sqrt (cells a Q W z).card
  let C := 2 * Real.exp 2 * ((m:ℝ) * (2*(v:ℝ)))^m
  have ri : Integrable r := (sqrt_count mq hW.measurableSet hc qf hW.measure_lt_top.ne qp).1
  have rp : Integrable (fun x : Fin m → Space d => ∏ i, r (x i)) :=
    Integrable.fintype_prod (f := fun _ => r) (μ := fun _ => volume) (fun _ => ri)
  change (∫ x in univ.pi (fun _ => W), F x) ≤ C * (∫ z, r z)^m
  by_cases hint : IntegrableOn F (univ.pi (fun _ => W))
  · rw [periodize (MeasurableSet.pi countable_univ (fun _ _ => mq))
      (MeasurableSet.pi countable_univ (fun _ _ => hW.measurableSet)) (covers_pi hc m) hint]
    calc
      _ ≤ ∫ z : Fin m → Space d, C * ∏ i, r (z i) := by
        refine integral_mono_of_nonneg ?_ (rp.const_mul _) ?_
        · exact ae_of_all _ (fun z => Finset.sum_nonneg (fun j _ => sq_nonneg
            (hermiteMoment P (fun i => Z (a (j i) + z i)))))
        · refine ae_of_all _ (fun z => ?_)
          dsimp only
          rw [cells_pi]
          exact finite_bound hm hv (fun i j => Z (a j + z i))
            (fun i => cells a Q W (z i)) (fun _ _ => hZ.1 _)
            (fun i => separated_independent hZ sep _ _)
      _ = _ := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_pow r, Fintype.card_fin]
  · rw [integral_undef hint]
    exact mul_nonneg (by unfold C; positivity)
      (pow_nonneg (integral_nonneg (fun _ => Real.sqrt_nonneg _)) _)


/-- For the usual interpretation of the spatial integral, measurability on its
compact domain suffices. -/
lemma spatial_integrable {n d : ℕ} (hn : 0 < n)
    {Z : Space d → Ω → ℝ} {f : Space d → ℝ} (hZ : GaussianField P Z v f)
    {W : Set (Space d)} (hW : IsCompact W)
    (hm : AEStronglyMeasurable
      (fun x : Fin (2*n) → Space d => hermiteMoment P (fun i => Z (x i)) ^ 2)
      (volume.restrict (univ.pi (fun _ => W)))) :
    IntegrableOn (fun x : Fin (2*n) → Space d => hermiteMoment P (fun i => Z (x i)) ^ 2)
      (univ.pi (fun _ => W)) := by
  let c := (8:ℝ)^n * n.factorial * (v:ℝ)^n
  have hw : IsCompact (univ.pi (fun _ : Fin (2*n) => W)) := isCompact_univ_pi (fun _ => hW)
  have hc : IntegrableOn (fun _ : Fin (2*n) → Space d => c^2) (univ.pi (fun _ => W)) :=
    integrableOn_const hw.measure_lt_top.ne
  unfold IntegrableOn at *
  apply hc.mono' hm
  refine ae_of_all _ (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (pointwise hn (v := v) (fun i => Z (x i)) (fun _ => v)
      (fun _ => hZ.1 _) (fun _ => le_rfl)) _


lemma factorial_bound {n : ℕ} (hn : 0 < n) {w v : ℝ} (hw : 0 ≤ w) (hv : 0 ≤ v) :
    (2 * Real.exp 2 * (((2*n:ℕ):ℝ) * (2*v))^(2*n)) * (Real.exp 1 * w)^n ≤
       ((2*Real.exp 2)*(4*Real.exp 1)^2*Real.exp 1)^n *
         (n.factorial:ℝ)^2 * w^n * v^(2*n) := by
  have he : 1 ≤ 2*Real.exp 2 := by linarith [Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 2)]
  have he' : 2*Real.exp 2 ≤ (2*Real.exp 2)^n :=
    by simpa using pow_le_pow_right₀ he hn
  have hpow : (n:ℝ)^n ≤ Real.exp 1 ^ n * (n.factorial:ℝ) := by
    have e := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) n
    rw [← Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ (by positivity)).mp e
  have e : (((2*n:ℕ):ℝ) * (2*v))^(2*n) = (4^n * (n:ℝ)^n * v^n)^2 := by
    rw [Nat.mul_comm, pow_mul]
    push_cast
    rw [show (n:ℝ)*2*(2*v) = 4*(n:ℝ)*v by ring]
    simp only [mul_pow]
  rw [e]
  calc
    _ ≤ (2*Real.exp 2)^n * (4^n * (Real.exp 1^n * (n.factorial:ℝ)) * v^n)^2 *
        (Real.exp 1*w)^n := by gcongr
    _ = _ := by
      rw [Nat.mul_comm, pow_mul]
      simp only [mul_pow, pow_right_comm (4:ℝ) 2 n]
      ring


lemma spatial_bound {n d : ℕ} (hn : 0 < n)
    {Z : Space d → Ω → ℝ} {f : Space d → ℝ} (hZ : GaussianField P Z v f)
    {W : Set (Space d)} (hW : IsCompact W) :
    spatialMoment n P Z W ≤ ((2*Real.exp 2)*(4*Real.exp 1)^2*Real.exp 1)^n *
      (n.factorial:ℝ)^2 * (volume.real W)^n * (v:ℝ)^(2*n) := by
  by_cases hv : v = 0
  · subst v
    have hz (x : Fin (2*n) → Space d) :
        hermiteMoment P (fun i => Z (x i)) = 0 := by
      have h := pointwise hn (v := 0) (fun i => Z (x i)) (fun _ => 0)
        (fun _ => hZ.1 _) (fun _ => le_rfl)
      simpa [hn.ne'] using h
    simp [spatialMoment, hz, hn.ne']
  obtain ⟨s,a,Q,mq,qf,qp,qu,hc,sep⟩ := lattice hW
  have b := (sqrt_count mq hW.measurableSet hc qf hW.measure_lt_top.ne qp).2
  have bw := b.trans (mul_le_mul_of_nonneg_right qu measureReal_nonneg)
  refine (residue_bound (show 0 < 2*n by positivity) hv hZ mq qf qp hc sep hW).trans ?_
  refine le_trans ?_ (factorial_bound hn measureReal_nonneg v.coe_nonneg)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) bw _

end Hermite484290

end

theorem OMA.solution : type_of% @OMA.S_mo_484290.main := by
  refine ⟨?_, ?_, Hermite484290.obstruction,
    (2*Real.exp 2)*(4*Real.exp 1)^2*Real.exp 1, by positivity, ?_⟩
  · intro Ω _ P _ n hn X v w _ hX hw
    exact Hermite484290.pointwise hn X w hX hw
  · intro Ω _ P _ n X hX h0 s ho hi
    exact Hermite484290.decorrelation X hX h0 s ho hi
  · intro Ω _ P _ n d hn Z v f hZ W hW
    exact Hermite484290.spatial_bound hn hZ hW

