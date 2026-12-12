import OMAStatements.S_mo_64693

/-!
# Phase perturbations in oscillatory integrals

Credit: @MMexicann
Source: https://mathoverflow.net/questions/64693

We estimate the square by writing it as an integral of autocorrelations.
For a translation by r u with u a unit vector, divide the phase difference
by r algebraically. The resulting polynomial extends to r = 0 and its
directional derivative along u is at least one. Integrating by parts in
that direction gives decay at frequency t r. The parameter derivative
costs at most one such frequency factor, which one more integration by
parts pays for. Integrating the estimates over translation vectors gives
quadratic decay in time. A spatial integration by parts absorbs the
spatial weight into another smooth compact family of amplitudes.
-/

open MeasureTheory Set OMA.S_mo_64693 Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section
namespace Osc64693

-- Normalizing the difference before differentiating avoids degeneracy
-- when the two arguments of the phase nearly coincide.
def slope (e s r : ℝ) (u y : Plane) :=
  let a := ‖y + r • u‖ ^ 2
  let b := ‖y‖ ^ 2
  let l := 2 * inner ℝ y u + r
  l / 2 + e * l * (a + b) / 8 + s * l * (a^2 + a*b + b^2)

lemma inc (r : ℝ) {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    ‖y + r • u‖ ^ 2 - ‖y‖ ^ 2 = r * (2 * inner ℝ y u + r) := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma slope_eq (e s r : ℝ) {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    phase e s (y+r • u) - phase e s y = r * slope e s r u y := by
  have he := sub_eq_iff_eq_add.mp (inc r hu y)
  simp only [phase, slope, he]
  ring

lemma slope_smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ × Plane) × Plane =>
    slope p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  have hi : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ × Plane) × Plane =>
      inner ℝ p.2 p.1.2.2.2) := ContDiff.inner ℝ (by fun_prop) (by fun_prop)
  have hn : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ × Plane) × Plane =>
      ‖p.2 + p.1.2.2.1 • p.1.2.2.2‖ ^ 2) := ContDiff.norm_sq ℝ (by fun_prop)
  have hn' : ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ × Plane) × Plane =>
      ‖p.2‖ ^ 2) := ContDiff.norm_sq ℝ (by fun_prop)
  unfold slope
  dsimp only
  fun_prop

private lemma alg_slope (a b l r e s : ℝ) (hab : a - b = r * l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hs : 0 ≤ s) :
    1 ≤ 2 / (2 : ℝ) + (e * 2 * (a + b) + e * l * ((l + r) + (l - r))) / 8 +
    (s * 2 * (a ^ 2 + a * b + b ^ 2) +
      s * l * (2 * a * (l + r) + ((l + r) * b + a * (l - r)) + 2 * b * (l - r))) := by
  have idn : 2 * a * (l + r) + ((l + r) * b + a * (l - r)) + 2 * b * (l - r) =
      l * (3 * (a+b) + r^2) := by rw [sub_eq_iff_eq_add.mp hab]; ring
  rw [idn, show l + r + (l-r) = 2*l by ring, show e*l*(2*l) = 2*e*l^2 by ring,
    show s*l*(l*(3*(a+b)+r^2)) = s*l^2*(3*(a+b)+r^2) by ring, div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma slope_pos {e s : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (r : ℝ)
    {u : Plane} (hu : ‖u‖ = 1) (y : Plane) :
    1 ≤ fderiv ℝ (slope e s r u) y u := by
  let Y := fun t : ℝ => y + t • u
  let l := 2 * inner ℝ y u + r
  let a := ‖y+r • u‖ ^ 2
  let b := ‖y‖ ^ 2
  have dy : HasDerivAt Y u 0 := by
    simpa [Y] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add y
  have hy : Y 0 = y := by simp [Y]
  have da : HasDerivAt (fun t => ‖Y t + r • u‖ ^ 2) (l+r) 0 := by
    have d := (dy.add_const (r • u)).norm_sq
    rw [hy, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at d
    convert d using 1
    dsimp [l]
    ring
  have db : HasDerivAt (fun t => ‖Y t‖ ^ 2) (l-r) 0 := by
    simpa [l,hy] using dy.norm_sq
  have dl : HasDerivAt (fun t => 2 * inner ℝ (Y t) u + r) 2 0 := by
    simpa [real_inner_self_eq_norm_sq,hu] using
      ((dy.inner ℝ (hasDerivAt_const (0:ℝ) u)).const_mul 2).add_const r
  have d := ((dl.div_const 2).add (((dl.const_mul e).mul (da.add db)).div_const 8)).add
    ((dl.const_mul s).mul (((da.pow 2).add (da.mul db)).add (db.pow 2)))
  have hdiff : DifferentiableAt ℝ (slope e s r u) y := by
    exact ((slope_smooth.comp (show ContDiff ℝ ∞ (fun z : Plane => ((e,s,r,u),z)) by
      fun_prop)).differentiable (by simp)) y
  have df : HasDerivAt (fun t => slope e s r u (Y t)) (fderiv ℝ (slope e s r u) y u) 0 :=
    hdiff.hasFDerivAt.hasLineDerivAt u
  have hid := df.unique d
  simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, hy, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hid
  rw [hid]
  convert alg_slope a b l r e s (inc r hu y) (sq_nonneg _) (sq_nonneg _) he hs using 1

end Osc64693
end

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace Osc64693

abbrev E := EuclideanSpace ℝ (Fin 2)

private def safeDen (x : ℝ) : ℝ :=
  x + (x^2 + 1) * (1 - Real.smoothTransition x)

private lemma safeDen_pos (x : ℝ) : 0 < safeDen x := by
  unfold safeDen
  rcases le_or_gt x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h]
    nlinarith [sq_nonneg (x + 1 / 2)]
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.smoothTransition.le_one x)))

private lemma safeDen_eq (x : ℝ) (hx : 1 ≤ x) : safeDen x = x := by
  simp [safeDen, Real.smoothTransition.one_of_one_le hx]

private lemma safeDen_smooth : ContDiff ℝ ∞ safeDen := by
  unfold safeDen
  exact contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).mul
    (contDiff_const.sub Real.smoothTransition.contDiff))

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private def dirY {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : P × E → F) (d : P → E) (x : P × E) : F :=
  fderiv ℝ (fun z ↦ H (x.1, z)) x.2 (d x.1)

private lemma dirY_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : P × E → F} {d : P → E} (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (dirY H d) := by
  apply ContDiff.fderiv_apply (f := fun x : P × E ↦ fun z : E ↦ H (x.1, z))
    (m := ∞) _ contDiff_snd (hd.comp contDiff_fst) (by simp)
  exact hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

private def wave (H : E → ℝ) (t : ℝ) (x : E) : ℂ :=
  Complex.exp (↑(-(t * H x)) * Complex.I)

private lemma wave_norm (H : E → ℝ) (t : ℝ) (x : E) : ‖wave H t x‖ = 1 := by
  simp [wave, Complex.norm_exp]

private lemma wave_smooth {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (t : ℝ) :
    ContDiff ℝ ∞ (wave H t) := by
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hH).neg).mul contDiff_const).cexp

private lemma wave_deriv {H : E → ℝ} (hH : ContDiff ℝ ∞ H) (t : ℝ) (x v : E) :
    fderiv ℝ (wave H t) x v =
      (-(t : ℂ) * Complex.I) * wave H t x * (fderiv ℝ H x v : ℂ) := by
  have a := (hH.differentiable (by simp) x).hasFDerivAt
  have b := (((Complex.ofRealCLM.hasFDerivAt).comp x (a.const_mul t).neg).mul_const
    Complex.I).cexp
  apply (congrArg (fun g : E →L[ℝ] ℂ ↦ g v) b.fderiv).trans
  simp [wave]
  ring

private lemma basic_bound {K : Set P} {B : Set E} {H : P × E → ℝ} {A : P × E → ℂ}
    (hK : IsCompact K) (hB : IsCompact B) (hA : ContDiff ℝ ∞ A)
    (hs : ∀ p y, y ∉ B → A (p, y) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ t : ℝ,
      ‖∫ y, wave (fun z ↦ H (p, z)) t y * A (p, y)‖ ≤ C := by
  obtain ⟨M, hM⟩ := (hK.prod hB).exists_bound_of_continuousOn hA.continuous.continuousOn
  refine ⟨1 + |M * volume.real B|, by positivity, ?_⟩
  intro p hp t
  let f := fun y : E ↦ wave (fun z ↦ H (p, z)) t y * A (p, y)
  have he : ∀ y, y ∉ B → f y = 0 := fun y hy ↦ by simp [f, hs p y hy]
  change ‖∫ y, f y‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (norm_setIntegral_le_of_norm_le_const (C := M) (hB.measure_lt_top) ?_).trans ?_
  · intro y hy
    simpa [f, norm_mul, wave_norm] using hM (p, y) ⟨hp, hy⟩
  · linarith [le_abs_self (M * volume.real B)]

private lemma by_parts {H : E → ℝ} {a b : E → ℂ} {v : E}
    (hH : ContDiff ℝ ∞ H) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (ha : ∀ y, (fderiv ℝ H y v : ℂ) * b y = a y) (t : ℝ) :
    |t| * ‖∫ y, wave H t y * a y‖ = ‖∫ y, wave H t y * fderiv ℝ b y v‖ := by
  have hw := wave_smooth hH t
  have dw : Continuous (fun x ↦ fderiv ℝ (wave H t) x v) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have db : Continuous (fun x ↦ fderiv ℝ b x v) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := wave H t) (g := b) (v := v)
    ((dw.mul hb.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := fun x ↦ fderiv ℝ (wave H t) x v)))
    ((hw.continuous.mul db).integrable_of_hasCompactSupport
      ((hs.fderiv_apply ℝ v).mul_left (f := wave H t)))
    ((hw.continuous.mul hb.continuous).integrable_of_hasCompactSupport
      (hs.mul_left (f := wave H t)))
    (fun x _ ↦ hw.differentiable (by simp) x)
    (fun x _ ↦ hb.differentiable (by simp) x)
  have he : (fun y ↦ fderiv ℝ (wave H t) y v * b y) =
      fun y ↦ (-(t : ℂ) * Complex.I) * (wave H t y * a y) := by
    funext y
    rw [wave_deriv hH, ← ha y]
    ring
  rw [eq, he, integral_const_mul, norm_neg, norm_mul, norm_mul, norm_neg,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma shift_amp {K : Set P} {B : Set E} {H : P × E → ℝ} {A : P × E → ℂ}
    {d : P → E} (hB : IsCompact B) (hH : ContDiff ℝ ∞ H) (hA : ContDiff ℝ ∞ A)
    (hd : ContDiff ℝ ∞ d) (hs : ∀ p y, y ∉ B → A (p, y) = 0)
    (hpos : ∀ p ∈ K, ∀ y, 1 ≤ fderiv ℝ (fun z ↦ H (p, z)) y (d p)) :
    ∃ G : P × E → ℂ, ContDiff ℝ ∞ G ∧ (∀ p y, y ∉ B → G (p, y) = 0) ∧
      ∀ p ∈ K, ∀ t : ℝ,
        |t| * ‖∫ y, wave (fun z ↦ H (p, z)) t y * A (p, y)‖ =
          ‖∫ y, wave (fun z ↦ H (p, z)) t y * G (p, y)‖ := by
  let D (x : P × E) : ℂ := ↑(safeDen (dirY H d x))
  have dn (x : P × E) : D x ≠ 0 := Complex.ofReal_ne_zero.mpr (safeDen_pos _).ne'
  let Q (x : P × E) := A x / D x
  have hD : ContDiff ℝ ∞ D :=
    Complex.ofRealCLM.contDiff.comp (safeDen_smooth.comp (dirY_smooth hH hd))
  have hQ : ContDiff ℝ ∞ Q := by
    simpa [Q, div_eq_mul_inv] using hA.mul (hD.inv dn)
  have sub (p : P) : tsupport (fun y ↦ Q (p, y)) ⊆ B := by
    apply closure_minimal _ hB.isClosed
    intro y hy
    by_contra hb
    exact hy (by simp [Q, hs p y hb])
  refine ⟨dirY Q d, dirY_smooth hQ hd, ?_, ?_⟩
  · intro p y hy
    unfold dirY
    have hn : y ∉ tsupport (fun y ↦ Q (p, y)) := fun h ↦ hy (sub p h)
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl
  · intro p hp t
    apply by_parts (H := fun y ↦ H (p, y)) (b := fun y ↦ Q (p, y)) (v := d p)
      (hH.comp (contDiff_const.prodMk contDiff_id))
      (hQ.comp (contDiff_const.prodMk contDiff_id))
      (hB.of_isClosed_subset (isClosed_tsupport _) (sub p))
    intro y
    have e : (fderiv ℝ (fun z ↦ H (p, z)) y (d p) : ℂ) = D (p, y) := by
      exact congrArg Complex.ofReal (safeDen_eq _ (hpos p hp y)).symm
    rw [e]
    exact mul_div_cancel₀ _ (dn _)


/-- Uniform nonstationary phase for a compactly supported smooth family,
with a parameter-dependent direction constant in the integration variable. -/
lemma uniform_ibp [FiniteDimensional ℝ P] {K : Set P} {B : Set E}
    {H : P × E → ℝ} {A : P × E → ℂ} {d : P → E}
    (hK : IsCompact K) (hB : IsCompact B) (hH : ContDiff ℝ ∞ H)
    (hA : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ d)
    (hs : ∀ p y, y ∉ B → A (p, y) = 0)
    (hpos : ∀ p ∈ K, ∀ y, 1 ≤ fderiv ℝ (fun z ↦ H (p, z)) y (d p)) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ t : ℝ,
      (1 + |t|)^n * ‖∫ y, Complex.exp (↑(-(t * H (p, y))) * Complex.I) * A (p, y)‖ ≤ C := by
  change ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ t : ℝ,
    (1 + |t|)^n * ‖∫ y, wave (fun z ↦ H (p, z)) t y * A (p, y)‖ ≤ C
  induction n generalizing A with
  | zero =>
    simpa only [pow_zero, one_mul] using basic_bound (H := H) hK hB hA hs
  | succ n ih =>
    obtain ⟨G, hG, hsG, he⟩ := shift_amp hB hH hA hd hs hpos
    obtain ⟨C, hC, eC⟩ := ih hA hs
    obtain ⟨D, hD, eD⟩ := ih hG hsG
    refine ⟨C + D, add_pos hC hD, ?_⟩
    intro p hp t
    rw [pow_succ, mul_add, mul_one, add_mul, mul_assoc, he p hp t]
    exact add_le_add (eC p hp t) (eD p hp t)

end Osc64693
end

open OMA.S_mo_64693 MeasureTheory Set
open scoped ContDiff

namespace Osc64693

noncomputable section

abbrev Q := ℝ × ℝ × Plane

lemma phase_smooth : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => phase p.1.1 p.1.2 p.2) := by
  unfold phase
  have hs : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × Plane => ‖p.2‖ ^ 2) :=
    contDiff_snd.norm_sq ℝ
  fun_prop

private lemma phase_smooth_right (e s : ℝ) : ContDiff ℝ ∞ (phase e s) := by
  have hs : ContDiff ℝ ∞ (fun y : Plane => ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  unfold phase
  fun_prop

/-- A single integration by parts transfers the extra spatial weight to this
amplitude. Its last three parameters are t/(1+|t|), 1/(1+|t|), and the direction of x. -/
private def amp (f : Plane → ℂ) (z : (ℝ × ℝ × Q) × Plane) : ℂ :=
  let q := z.1.2.2
  f z.2 - (q.1 : ℂ) * ↑(fderiv ℝ (phase z.1.1 z.1.2.1) z.2 q.2.2) * f z.2 -
    Complex.I * (q.2.1 : ℂ) * fderiv ℝ f z.2 q.2.2

set_option maxHeartbeats 600000 in
private lemma amp_smooth {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (amp f) := by
  have hp : ContDiff ℝ ∞ (Function.uncurry
      (fun z : (ℝ × ℝ × Q) × Plane => phase z.1.1 z.1.2.1)) := by
    have hs : ContDiff ℝ ∞ (fun w : ((ℝ × ℝ × Q) × Plane) × Plane => ‖w.2‖ ^ 2) :=
      contDiff_snd.norm_sq ℝ
    unfold Function.uncurry phase
    fun_prop
  have hd : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × Q) × Plane =>
      fderiv ℝ (phase z.1.1 z.1.2.1) z.2 z.1.2.2.2.2) :=
    hp.fderiv_apply contDiff_snd (by fun_prop) (by simp)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hCast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold amp
  dsimp only
  fun_prop

private def spatialWave (e s : ℝ) (x : Plane) (t : ℝ) (y : Plane) : ℂ :=
  Complex.exp (↑(-(inner ℝ x y + t * phase e s y)) * Complex.I)


private lemma deriv_spatialWave (e s : ℝ) (x : Plane) (t : ℝ) (y u : Plane) :
    fderiv ℝ (spatialWave e s x t) y u =
      spatialWave e s x t y * (Complex.I * ↑(-(inner ℝ x u + t * fderiv ℝ (phase e s) y u))) := by
  have hp := ((phase_smooth_right e s).differentiable (by simp) y).hasFDerivAt
  have hl := ((innerSL ℝ x).hasFDerivAt (x := y)).add (hp.const_mul t)
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp y hl.neg).mul_const Complex.I).cexp
  rw [show fderiv ℝ (spatialWave e s x t) y = _ from he.fderiv]
  rfl

private lemma spatialWave_smooth (e s : ℝ) (x : Plane) (t : ℝ) :
    ContDiff ℝ ∞ (spatialWave e s x t) := by
  have hp := phase_smooth_right e s
  change ContDiff ℝ ∞ (fun y =>
    Complex.exp (Complex.ofRealCLM (-((innerSL ℝ x) y + t * phase e s y)) * Complex.I))
  fun_prop


private lemma spatial_aux {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (x u : Plane) (hu : inner ℝ x u = ‖x‖) (t e s : ℝ) :
    osc e s x t (fun y =>
      amp f ((e,s,t / (1 + |t|),1 / (1 + |t|),u), y)) =
      ↑((1 + |t| + ‖x‖) / (1 + |t|)) * osc e s x t f := by
  let w := spatialWave e s x t
  have hw : ContDiff ℝ ∞ w := spatialWave_smooth e s x t
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hdw : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have i₀ : Integrable (fun y => w y * f y) :=
    (hw.continuous.mul hf.continuous).integrable_of_hasCompactSupport (hc.mul_left (f := w))
  have i₁ : Integrable (fun y => w y * fderiv ℝ f y u) :=
    (hw.continuous.mul (hdf.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ u).mul_left (f := w))
  have i₂ : Integrable (fun y => fderiv ℝ w y u * f y) :=
    ((hdw.continuous.clm_apply continuous_const).mul hf.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun y => fderiv ℝ w y u))
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₂ i₁ i₀
    (fun y _ => hw.differentiable (by simp) y) (fun y _ => hf.differentiable (by simp) y)
  let c : ℂ := ↑((1 + |t| + ‖x‖) / (1 + |t|))
  let b : ℂ := Complex.I * ↑(1 / (1 + |t|))
  calc
    _ = ∫ y, c * (w y * f y) -
        b * (w y * fderiv ℝ f y u + fderiv ℝ w y u * f y) := by
      apply integral_congr_ae
      filter_upwards with y
      change w y * amp f _ = _
      rw [show fderiv ℝ w y u = _ from deriv_spatialWave e s x t y u, hu]
      dsimp only [amp, b, c, w]
      push_cast
      have h : (1 + (↑|t| : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1 + |t| : ℝ) ≠ 0 by positivity)
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    _ = _ := by
      have ii : Integrable (fun y => w y * fderiv ℝ f y u + fderiv ℝ w y u * f y) := i₁.add i₂
      rw [integral_sub (i₀.const_mul c) (ii.const_mul b),
        integral_const_mul, integral_const_mul, integral_add i₁ i₂, ibp, neg_add_cancel,
        mul_zero, sub_zero]
      rfl


theorem spatial {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ (K : Set Q) (B : Set Plane) (A : (ℝ × ℝ × Q) × Plane → ℂ),
      IsCompact K ∧ IsCompact B ∧ ContDiff ℝ ∞ A ∧ (∀ p y, y ∉ B → A (p,y) = 0) ∧
        ∀ (x : Plane) (t : ℝ), ∃ q ∈ K, ∀ e s : ℝ,
          osc e s x t (fun y => A ((e,s,q), y)) =
            ↑((1 + |t| + ‖x‖) / (1 + |t|)) * osc e s x t f := by
  refine ⟨Metric.closedBall 0 1, tsupport f, amp f, isCompact_closedBall _ _, hc,
    amp_smooth hf, ?_, ?_⟩
  · intro p y hy
    simp [amp, image_eq_zero_of_notMem_tsupport hy, fderiv_of_notMem_tsupport ℝ hy]
  · intro x t
    let u := ‖x‖⁻¹ • x
    have hu : inner ℝ x u = ‖x‖ := by
      by_cases hx : x = 0
      · simp [hx]
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hx]
    have hv : ‖u‖ ≤ 1 := by
      by_cases hx : x = 0
      · simp [u, hx]
      simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    refine ⟨(t / (1 + |t|),1 / (1 + |t|),u), ?_, fun e s => spatial_aux hf hc x u hu t e s⟩
    have ht : 0 < 1 + |t| := by positivity
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_one, div_le_one ht]
    exact ⟨le_add_of_nonneg_left zero_le_one, le_add_of_nonneg_right (abs_nonneg _), hv⟩

end
end Osc64693

open MeasureTheory Set OMA.S_mo_64693 Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section
namespace Osc64693

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {B : Set Plane}

lemma int_compact {F : Plane → ℂ} (hB : IsCompact B) (hf : Continuous F)
    (hz : ∀ y, y ∉ B → F y = 0) : Integrable F :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hB
    (fun y hy => Classical.byContradiction fun hn => hy (hz y hn)))

lemma diff_int {F D : ℝ → Plane → ℂ} (hB : IsCompact B)
    (hf : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry D))
    (hfz : ∀ s y, y ∉ B → F s y = 0) (hdz : ∀ s y, y ∉ B → D s y = 0)
    (hder : ∀ s y, HasDerivAt (fun a => F a y) (D s y) s) (s : ℝ) :
    HasDerivAt (fun a => ∫ y, F a y) (∫ y, D s y) s := by
  let S := Icc (s-1) (s+1)
  have hn : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hsc : IsCompact S := isCompact_Icc
  obtain ⟨M,hM⟩ := (hsc.prod hB).exists_bound_of_continuousOn hd.continuousOn
  have hc : ∀ a, Continuous (F a) :=
    fun a => hf.comp (continuous_const.prodMk continuous_id)
  have hd' : Continuous (D s) := hd.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := B.indicator (fun _ => M)) (F := F) (F' := D) hn
    (.of_forall fun a => (hc a).aestronglyMeasurable) (int_compact hB (hc s) (hfz s))
    hd'.aestronglyMeasurable ?_ ?_ (.of_forall fun y a _ => hder a y)).2
  · apply ae_of_all
    intro y a ha
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact hM (a,y) ⟨ha,hy⟩
    · rw [indicator_of_notMem hy, hdz a y hy, norm_zero]
  · exact (integrable_indicator_iff hB.measurableSet).mpr
      (integrableOn_const hB.measure_lt_top.ne)

abbrev Family (P : Type) := (ℝ × P) × Plane

def ds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : Family P → F) (b : Family P) :=
  fderiv ℝ (fun s => G ((s,b.1.2),b.2)) b.1.1 1

lemma ds_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Family P → F}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (ds G) := by
  apply ContDiff.fderiv_apply (f := fun b : Family P => fun s : ℝ => G ((s,b.1.2),b.2))
    (m := ∞) _ (contDiff_fst.comp contDiff_fst) contDiff_const (by simp)
  exact hG.comp (show ContDiff ℝ ∞ (fun w : Family P × ℝ =>
    ((w.2,w.1.1.2),w.1.2)) by fun_prop)

lemma ds_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Family P → F}
    (hG : ContDiff ℝ ∞ G) (s : ℝ) (p : P) (y : Plane) :
    HasDerivAt (fun a => G ((a,p),y)) (ds G ((s,p),y)) s := by
  have h : ContDiff ℝ ∞ (fun a => G ((a,p),y)) := hG.comp
    (show ContDiff ℝ ∞ (fun a : ℝ => ((a,p),y)) by fun_prop)
  exact ((h.differentiable (by simp)) s).hasFDerivAt.hasDerivAt

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma ds_zero {A : Family P → ℂ} (hs : ∀ p y, y ∉ B → A (p,y) = 0) :
    ∀ p y, y ∉ B → ds A (p,y) = 0 := by
  intro p y hy
  simp [ds, hs _ y hy]

def cis8 (x : ℝ) : ℂ := Complex.exp (↑x * Complex.I)
lemma cis8_norm (x : ℝ) : ‖cis8 x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma cis8_cont : Continuous cis8 := by unfold cis8; fun_prop

def amp8 (H : Family P → ℝ) (A : Family P → ℂ) (b : Family P) :=
  (↑(ds H b) : ℂ) * A b

def kernel (H : Family P → ℝ) (A : Family P → ℂ) (p : P) (t s : ℝ) :=
  ∫ y, cis8 (-(t * H ((s,p),y))) * A ((s,p),y)

private lemma int_slice (hB : IsCompact B) {F : ℝ → Plane → ℂ}
    (hc : Continuous (Function.uncurry F)) (s : ℝ) (hz : ∀ y, y ∉ B → F s y = 0) :
    Integrable (F s) := by
  have hh : Continuous (F s) := hc.comp (continuous_const.prodMk continuous_id)
  exact int_compact hB hh hz

private lemma cont_comb {F G : ℝ → Plane → ℂ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G)) (c : ℂ) :
    Continuous (Function.uncurry fun a y => F a y + c * G a y) :=
  hf.add (continuous_const.mul hg)

set_option maxHeartbeats 460000 in
lemma kernel_deriv {H : Family P → ℝ} {A : Family P → ℂ}
    (hB : IsCompact B) (hH : ContDiff ℝ ∞ H) (hA : ContDiff ℝ ∞ A)
    (hs : ∀ p y, y ∉ B → A (p,y) = 0) (p : P) (t s : ℝ) :
    HasDerivAt (kernel H A p t)
      (kernel H (ds A) p t s + (-(t : ℂ) * Complex.I) * kernel H (amp8 H A) p t s) s := by
  let V := fun a y => cis8 (-(t * H ((a,p),y)))
  let W := fun (G : Family P → ℂ) a y => V a y * G ((a,p),y)
  let c := -(t : ℂ) * Complex.I
  have hc : ∀ G, Continuous G → Continuous (Function.uncurry (W G)) := by
    intro G hG
    unfold W V Function.uncurry
    have hc' := hH.continuous
    have hc'' := cis8_cont
    fun_prop
  have hd := (ds_smooth hA).continuous
  have hD : Continuous (amp8 H A) := by
    have h := (ds_smooth hH).continuous
    exact (Complex.continuous_ofReal.comp h).mul hA.continuous
  have hi {G : Family P → ℂ} (hG : Continuous G) (hz : ∀ p y, y ∉ B → G (p,y) = 0) :
      Integrable (W G s) := by
    apply int_slice hB (hc G hG) s
    intro y hy
    simp [W,hz _ y hy]
  have ha : ∀ b y, y ∉ B → amp8 H A (b,y) = 0 := fun b y hy => by simp [amp8,hs b y hy]
  let D := fun a y => W (ds A) a y + c * W (amp8 H A) a y
  have de : HasDerivAt (kernel H A p t) (∫ y, D s y) s := by
    have dct : Continuous (Function.uncurry D) :=
      cont_comb (hc (ds A) hd) (hc (amp8 H A) hD) c
    refine diff_int (F := W A) (D := D) hB (hc A hA.continuous) dct ?_ ?_ ?_ s
    · intro a y hy
      simp [W,hs _ y hy]
    · intro a y hy
      simp [D,W,ds_zero hs _ y hy,ha _ y hy]
    · intro a y
      have d := (((((ds_deriv hH a p y).const_mul t).neg).ofReal_comp.mul_const
        Complex.I).cexp).mul (ds_deriv hA a p y)
      convert d using 1
      · rfl
      simp only [D,W,c,V,cis8,amp8,Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_mul]
      ring
  have deq : (∫ y, D s y) =
      kernel H (ds A) p t s + c * kernel H (amp8 H A) p t s := by
    unfold D
    rw [integral_add (hi hd (ds_zero hs)) ((hi hD ha).const_mul c), integral_const_mul]
    rfl
  rwa [deq] at de

end Osc64693
end

open MeasureTheory Set OMA.S_mo_64693 Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section
namespace Osc64693

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

-- Differentiating the parameter costs at most one power of frequency.
-- We integrate by parts one extra time on the term containing that power.
set_option maxHeartbeats 600000 in
lemma kernel_est {K : Set P} {B : Set Plane} {H : Family P → ℝ}
    {A : Family P → ℂ} {d : ℝ × P → Plane}
    (hK : IsCompact K) (hB : IsCompact B) (hH : ContDiff ℝ ∞ H)
    (hA : ContDiff ℝ ∞ A) (hd : ContDiff ℝ ∞ d)
    (hs : ∀ p y, y ∉ B → A (p,y) = 0)
    (hpos : ∀ p ∈ (Icc (0:ℝ) 1) ×ˢ K, ∀ y, 1 ≤ fderiv ℝ (fun z => H (p,z)) y (d p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ t : ℝ,
      (∀ s ∈ Icc (0:ℝ) 1, (1+|t|)^3 * ‖kernel H A p t s‖ ≤ C) ∧
      ∀ s ∈ Icc (0:ℝ) 1,
        (1+|t|)^3 * ‖kernel H A p t 0 - kernel H A p t s‖ ≤ C * s := by
  have hc : IsCompact ((Icc (0:ℝ) 1) ×ˢ K) := isCompact_Icc.prod hK
  have hm : ContDiff ℝ ∞ (amp8 H A) :=
    (Complex.ofRealCLM.contDiff.comp (ds_smooth hH)).mul hA
  have hz : ∀ p y, y ∉ B → amp8 H A (p,y) = 0 :=
    fun p y hy => by simp [amp8, hs p y hy]
  obtain ⟨C₀, h₀, H₀⟩ := uniform_ibp hc hB hH hA hd hs hpos 3
  obtain ⟨C₁, h₁, H₁⟩ := uniform_ibp hc hB hH (ds_smooth hA) hd (ds_zero hs) hpos 3
  obtain ⟨C₂, h₂, H₂⟩ := uniform_ibp hc hB hH hm hd hz hpos 4
  let C := C₀ + C₁ + C₂
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro p hp t
  let T := 1 + |t|
  have ht : 0 < T := by dsimp [T]; positivity
  constructor
  · intro s h
    exact (H₀ (s,p) ⟨h,hp⟩ t).trans (by dsimp [C]; linarith)
  intro s h
  let dF := fun a => kernel H (ds A) p t a +
    (-(t : ℂ) * Complex.I) * kernel H (amp8 H A) p t a
  have hb : ∀ a ∈ Icc (0:ℝ) 1, ‖dF a‖ ≤ C / T^3 := by
    intro a ha
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hb₁ : T^3 * ‖kernel H (ds A) p t a‖ ≤ C₁ := H₁ (a,p) ⟨ha,hp⟩ t
    have hb₂ : T^4 * ‖kernel H (amp8 H A) p t a‖ ≤ C₂ := H₂ (a,p) ⟨ha,hp⟩ t
    refine le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ T^3)) ?_
    rw [mul_add, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, ← mul_assoc]
    have hx : T ^ 3 * |t| ≤ T ^ 4 := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    have h' := (mul_le_mul_of_nonneg_right hx (norm_nonneg (kernel H (amp8 H A) p t a))).trans hb₂
    exact (add_le_add hb₁ h').trans (by dsimp [C]; linarith)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := kernel H A p t) (f' := dF)
    (fun a _ => (kernel_deriv hB hH hA hs p t a).hasDerivWithinAt)
    hb (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) h
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg h.1, norm_sub_rev] at he
  calc
    _ ≤ T^3 * (C / T^3 * s) := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ T^3)
    _ = _ := by field_simp

end Osc64693
end

noncomputable section

open MeasureTheory Set OMA.S_mo_64693
open scoped ComplexConjugate

namespace Osc64693

def corr (G : Plane → ℂ) (z : Plane) := ∫ y, G (y + z) * conj (G y)

private lemma corr_joint {G : Plane → ℂ} (hg : Continuous G) (hc : HasCompactSupport G) :
    Integrable (Function.uncurry (fun z y ↦ G (y + z) * conj (G y)))
      ((volume : Measure Plane).prod volume) := by
  let L : Plane × Plane → Plane × Plane := fun w ↦ (w.1 - w.2, w.2)
  have he : Continuous L := (continuous_fst.sub continuous_snd).prodMk continuous_snd
  have hk : IsCompact (L '' (tsupport G ×ˢ tsupport G)) := (hc.prod hc).image he
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hg.comp (continuous_snd.add continuous_fst)).mul (hg.comp continuous_snd).star
  · apply HasCompactSupport.of_support_subset_isCompact hk
    rintro ⟨z, y⟩ h
    change G (y + z) * conj (G y) ≠ 0 at h
    refine ⟨(y + z, y), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, ?_⟩
    · exact left_ne_zero_of_mul h
    · exact fun hz ↦ h (by rw [hz, map_zero, mul_zero])
    · simp [L]

lemma corr_integrable {G : Plane → ℂ} (hg : Continuous G) (hc : HasCompactSupport G) :
    Integrable (corr G) :=
  (corr_joint hg hc).integral_prod_left

lemma corr_sq {G : Plane → ℂ} (hg : Continuous G) (hc : HasCompactSupport G) :
    (∫ z, corr G z) = ((‖∫ y, G y‖ ^ 2 : ℝ) : ℂ) := by
  unfold corr
  rw [integral_integral_swap (corr_joint hg hc)]
  simp_rw [integral_mul_const, integral_add_left_eq_self]
  rw [integral_const_mul, integral_conj, Complex.mul_conj, Complex.sq_norm]

private lemma decay_weight {t R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (F : Plane → ℂ)
    (hF : ∀ z, ‖z‖ ≤ R → (1 + |t| * ‖z‖)^3 * ‖F z‖ ≤ C)
    (hs : ∀ z, R < ‖z‖ → F z = 0) (z : Plane) :
    ‖F z‖ ≤ (1 + R)^3 * C * ((1 + ‖(1 + |t|) • z‖)^3)⁻¹ := by
  by_cases hz : ‖z‖ ≤ R
  · have hl : 1 + ‖(1 + |t|) • z‖ ≤ (1 + R) * (1 + |t| * ‖z‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
      linarith [show 0 ≤ R * (|t| * ‖z‖) by positivity]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm ‖F z‖]
    calc
      _ ≤ ((1 + R) * (1 + |t| * ‖z‖))^3 * ‖F z‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 3) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hF z hz) (by positivity)
  · rw [hs z (lt_of_not_ge hz), norm_zero]
    positivity

lemma integrate_decay : ∃ D : ℝ, 0 < D ∧ ∀ (t R C : ℝ), 0 ≤ R → 0 ≤ C →
    ∀ F : Plane → ℂ, (∀ z, ‖z‖ ≤ R → (1 + |t| * ‖z‖)^3 * ‖F z‖ ≤ C) →
      (∀ z, R < ‖z‖ → F z = 0) →
      ‖∫ z, F z‖ ≤ D * (1 + R)^3 * C / (1 + |t|)^2 := by
  let w (z : Plane) : ℝ := ((1 + ‖z‖)^3)⁻¹
  have dim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hi : Integrable w := by
    have h := integrable_one_add_norm (μ := (volume : Measure Plane))
      (r := ((3 : ℕ) : ℝ)) (by rw [dim]; norm_num)
    have e (z : Plane) : (1 + ‖z‖)^(-((3 : ℕ) : ℝ)) = w z := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    simpa only [e] using h
  let D := 1 + |∫ z, w z|
  have hd : (∫ z, w z) ≤ D := by unfold D; linarith [le_abs_self (∫ z, w z)]
  refine ⟨D, by unfold D; positivity, ?_⟩
  intro t R C hR hC F hF hs
  have ht : 0 < 1 + |t| := by positivity
  have ig := (hi.comp_smul ht.ne').const_mul ((1 + R)^3 * C)
  refine (norm_integral_le_of_norm_le ig
    (Filter.Eventually.of_forall (decay_weight hR hC F hF hs))).trans ?_
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume w _
    (hR := ht.le), dim, smul_eq_mul]
  calc
    _ ≤ (1 + R)^3 * C * (((1 + |t|)^2)⁻¹ * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = _ := by ring

end Osc64693

end

open MeasureTheory Set OMA.S_mo_64693 Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section
namespace Osc64693

abbrev Params := ℝ × Q × ℝ × Plane
abbrev Amplitudes := (ℝ × ℝ × Q) × Plane → ℂ

def coordinates (w : Family Params) : (ℝ × ℝ × ℝ × Plane) × Plane :=
  ((w.1.2.1,w.1.1,w.1.2.2.2.1,w.1.2.2.2.2), w.2)

def H8 := (fun p : (ℝ × ℝ × ℝ × Plane) × Plane =>
  slope p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) ∘ coordinates

def shifted (A : Amplitudes) (b : Family Params) :=
  A ((b.1.2.1,b.1.1,b.1.2.2.1), b.2 + b.1.2.2.2.1 • b.1.2.2.2.2) *
  conj (A ((b.1.2.1,b.1.1,b.1.2.2.1),b.2))

set_option maxHeartbeats 850000 in
lemma coordinates_smooth : ContDiff ℝ ∞ coordinates := by
  unfold coordinates
  fun_prop

lemma H8_smooth : ContDiff ℝ ∞ H8 := slope_smooth.comp coordinates_smooth

set_option maxHeartbeats 850000 in
lemma shifted_smooth {A : Amplitudes} (ha : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (shifted A) := by
  have h₁ := ha.comp (show ContDiff ℝ ∞ (fun b : Family Params =>
    ((b.1.2.1,b.1.1,b.1.2.2.1), b.2 + b.1.2.2.2.1 • b.1.2.2.2.2)) by fun_prop)
  have h₂ := ha.comp (show ContDiff ℝ ∞ (fun b : Family Params =>
    ((b.1.2.1,b.1.1,b.1.2.2.1),b.2)) by fun_prop)
  exact h₁.mul (Complex.conjCLE.contDiff.comp h₂)

def packet (A : Amplitudes) (e s : ℝ) (q : Q) (x : Plane) (t : ℝ) (y : Plane) :=
  Complex.exp (↑(-(inner ℝ x y + t * phase e s y)) * Complex.I) * A ((e,s,q),y)

lemma cis8_add (a b : ℝ) : cis8 (a+b) = cis8 a * cis8 b := by
  rw [cis8, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

lemma cis8_sub (a b : ℝ) : cis8 a * conj (cis8 b) = cis8 (a-b) := by
  unfold cis8
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_sub]
  congr 1
  ring

lemma corr_eq (A : Amplitudes) (e s : ℝ) (q : Q) (x : Plane) (t r : ℝ)
    {u : Plane} (hu : ‖u‖=1) :
    corr (packet A e s q x t) (r • u) =
      cis8 (-(inner ℝ x (r • u))) * kernel H8 (shifted A) (e,q,r,u) (t*r) s := by
  unfold corr kernel
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro y
  let a := -(inner ℝ x (y + r • u) + t * phase e s (y+r • u))
  let b := -(inner ℝ x y + t * phase e s y)
  have eq : a - b = -(inner ℝ x (r • u)) + -(t*r * slope e s r u y) := by
    unfold a b
    rw [inner_add_right, sub_eq_iff_eq_add.mp (slope_eq e s r hu y)]
    ring
  change cis8 a * A ((e,s,q),y+r • u) * conj (cis8 b * A ((e,s,q),y)) =
    cis8 _ * (cis8 (-(t*r * slope e s r u y)) * (A _ * conj (A _)))
  rw [map_mul, ← mul_assoc (cis8 _ : ℂ) (cis8 _ : ℂ), ← cis8_add, ← eq, ← cis8_sub]
  ring

end Osc64693
end

open MeasureTheory Set OMA.S_mo_64693 Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section
namespace Osc64693

lemma direction (z : Plane) : ∃ u : Plane, ‖u‖=1 ∧ z=‖z‖ • u := by
  by_cases hz : z=0
  · exact ⟨EuclideanSpace.single (0:Fin 2) (1:ℝ), by simp, by simp [hz]⟩
  have hn := norm_pos_iff.mpr hz
  refine ⟨‖z‖⁻¹ • z, ?_, (smul_inv_smul₀ hn.ne' z).symm⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hn.ne']

-- A bounded increment can be described by a radius and a point of the
-- unit circle. The normalized difference stays smooth even at radius zero.
set_option maxHeartbeats 1500000 in
lemma bound_corr {K : Set Q} {B : Set Plane} {A : Amplitudes} (hK : IsCompact K)
    (hB : IsCompact B) (hA : ContDiff ℝ ∞ A) (hs : ∀ p y, y ∉ B → A (p,y) = 0) :
    ∃ R C : ℝ, 0 ≤ R ∧ 0 < C ∧ ∀ q ∈ K, ∀ e ∈ Icc (0:ℝ) 1, ∀ (x : Plane) (t : ℝ),
      let F := fun s => corr (packet A e s q x t)
      (∀ s z, R < ‖z‖ → F s z = 0) ∧
      (∀ s ∈ Icc (0:ℝ) 1, ∀ z, ‖z‖ ≤ R → (1 + |t| * ‖z‖)^3 * ‖F s z‖ ≤ C) ∧
      ∀ z, ‖z‖ ≤ R → (1 + |t| * ‖z‖)^3 * ‖F 0 z - F (e^2) z‖ ≤ C * e^2 := by
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun y : Plane => y) B)
  let R := 2 * |M|
  let L : Set Params := Icc (0:ℝ) 1 ×ˢ K ×ˢ Icc (0:ℝ) R ×ˢ Metric.sphere (0:Plane) 1
  have hl : IsCompact L := isCompact_Icc.prod
    (hK.prod (isCompact_Icc.prod (isCompact_sphere _ _)))
  let d := fun p : ℝ × Params => p.2.2.2.2
  have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
  have hz : ∀ p y, y ∉ B → shifted A (p,y) = 0 := by
    intro p y hy
    simp [shifted,hs _ y hy]
  have hp : ∀ p ∈ (Icc (0:ℝ) 1) ×ˢ L, ∀ y, 1 ≤ fderiv ℝ (fun z => H8 (p,z)) y (d p) := by
    rintro ⟨s,e,q,r,u⟩ ⟨hs',he,_,_,hu⟩ y
    have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    exact slope_pos he.1 hs'.1 r hu' y
  obtain ⟨C,hC,h⟩ := kernel_est hl hB H8_smooth (shifted_smooth hA) hd hz hp
  refine ⟨R,C,by unfold R; positivity,hC,?_⟩
  intro q hq e he x t
  have hl' {z u : Plane} (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ R) : (e,q,‖z‖,u) ∈ L :=
    ⟨he,hq,⟨norm_nonneg _,hz⟩,by simpa [Metric.mem_sphere] using hu⟩
  constructor
  · intro s z hR
    change (∫ y, packet A e s q x t (y+z) * conj (packet A e s q x t y)) = 0
    apply integral_eq_zero_of_ae
    refine ae_of_all _ ?_
    intro y
    by_cases hy : y ∈ B
    · have hnot : y+z ∉ B := by
        intro hmem
        have hn : ‖z‖ ≤ ‖y+z‖ + ‖y‖ := by simpa using norm_sub_le (y+z) y
        unfold R at hR
        have hy' : ‖y‖ ≤ M := hM y hy
        have hz' : ‖y+z‖ ≤ M := hM (y+z) hmem
        linarith only [hn,hR,hy',hz',le_abs_self M]
      simp [packet,hs _ _ hnot]
    · simp [packet,hs _ _ hy]
  constructor
  · intro s hs' z hR
    obtain ⟨u,hu,eq⟩ := direction z
    have hh := (h _ (hl' hu hR) (t * ‖z‖)).1 s hs'
    have hc := corr_eq A e s q x t ‖z‖ hu
    rw [← eq] at hc
    rw [abs_mul, abs_norm] at hh
    dsimp only
    rw [hc,norm_mul,cis8_norm,one_mul]
    exact hh
  · intro z hR
    obtain ⟨u,hu,eq⟩ := direction z
    have he' : e^2 ∈ Icc (0:ℝ) 1 :=
      ⟨sq_nonneg _,pow_le_one₀ he.1 he.2⟩
    have hh := (h _ (hl' hu hR) (t * ‖z‖)).2 _ he'
    have hc := fun s => corr_eq A e s q x t ‖z‖ hu
    simp only [← eq] at hc
    rw [abs_mul, abs_norm] at hh
    dsimp only
    rw [hc,hc,← mul_sub,norm_mul,cis8_norm,one_mul]
    exact hh

end Osc64693
end

open OMA.S_mo_64693 MeasureTheory Set
open scoped ContDiff
namespace Osc64693
lemma stable {K : Set Q} {B : Set Plane} {A : (ℝ × ℝ × Q) × Plane → ℂ}
    (hK : IsCompact K) (hB : IsCompact B) (hA : ContDiff ℝ ∞ A)
    (hs : ∀ p y, y ∉ B → A (p,y) = 0) : ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K,
    ∀ e ∈ Set.Icc (0:ℝ) 1, ∀ (x : Plane) (t : ℝ),
      let F := fun s => ‖osc e s x t (fun y => A ((e,s,q), y))‖ ^ 2
      (∀ s ∈ Set.Icc (0:ℝ) 1, F s ≤ C / (1 + |t|)^2) ∧
        |F 0 - F (e^2)| ≤ C * e^2 / (1 + |t|)^2 := by
  obtain ⟨R, C, hR, hC, hc⟩ := bound_corr hK hB hA hs
  obtain ⟨D, hD, hd⟩ := integrate_decay
  refine ⟨D * (1 + R)^3 * C, by positivity, ?_⟩
  intro q hq e he x t
  obtain ⟨hz, h₁, h₂⟩ := hc q hq e he x t
  let G := fun s => packet A e s q x t
  have hg (s : ℝ) : Continuous (G s) := by
    have h := hA.continuous
    unfold G packet phase
    fun_prop
  have hk (s : ℝ) : HasCompactSupport (G s) := by
    apply HasCompactSupport.of_support_subset_isCompact hB
    intro y hy
    by_contra hn
    exact hy (by simp [G, packet, hs (e,s,q) y hn])
  have eq (s : ℝ) : (∫ z, corr (G s) z) =
      ((‖osc e s x t (fun y => A ((e,s,q), y))‖ ^ 2 : ℝ) : ℂ) :=
    corr_sq (hg s) (hk s)
  constructor
  · intro s hs'
    have h := hd t R C hR hC.le (corr (G s)) (h₁ s hs') (hz s)
    rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    exact h
  · have h := hd t R (C * e^2) hR (by positivity)
      (fun z => corr (G 0) z - corr (G (e^2)) z) h₂ (by
        intro z hzt
        exact sub_eq_zero.mpr ((hz 0 z hzt).trans (hz (e^2) z hzt).symm))
    rw [integral_sub (corr_integrable (hg 0) (hk 0)) (corr_integrable (hg _) (hk _)),
      eq, eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← mul_assoc (D * (1 + R)^3) C] at h
    exact h
end Osc64693

open OMA.S_mo_64693 MeasureTheory Set
open scoped ContDiff

namespace Osc64693

noncomputable section

private lemma fourth_continuous {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (e s : ℝ) : Continuous (fourth f e s) := by
  let G := fun (z : Plane × ℝ) (y : Plane) =>
    Complex.exp (↑(-(inner ℝ z.1 y + z.2 * phase e s y)) * Complex.I) * f y
  have hf' := hf.continuous
  have hG : Continuous (Function.uncurry G) := by
    unfold G Function.uncurry phase
    fun_prop
  have hI : Continuous (fun z => ∫ y in tsupport f, G z y) :=
    continuous_parametric_integral_of_continuous hG hc
  have eq (z : Plane × ℝ) : (∫ y in tsupport f, G z y) = osc e s z.1 z.2 f := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      simp [G, image_eq_zero_of_notMem_tsupport hy])
  simp_rw [eq] at hI
  exact hI.norm.pow 4

private def weight (z : Plane × ℝ) := ((1 + ‖z‖) ^ 4)⁻¹

private lemma integrable_weight : Integrable weight := by
  have h : (Module.finrank ℝ (Plane × ℝ) : ℝ) < ((4:ℕ) : ℝ) := by
    norm_num [Module.finrank_prod, Plane, finrank_euclideanSpace, Module.finrank_self]
  convert integrable_one_add_norm (μ := (volume : Measure Plane).prod (volume : Measure ℝ)) h using 1
  ext z
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rfl

private lemma compare_weight (z : Plane × ℝ) {a : ℝ} (ha : 0 ≤ a) :
    a / (1 + |z.2| + ‖z.1‖) ^ 4 ≤ a * weight z := by
  rw [weight, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left ha (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [add_assoc, Prod.norm_def, Real.norm_eq_abs]
  exact add_le_add_right (max_le (le_add_of_nonneg_left (abs_nonneg _))
    (le_add_of_nonneg_right (norm_nonneg _))) _

private lemma remove_time {a b d t : ℝ} (ht : 0 < t)
    (h : (d/t)^2 * a ≤ b / t^2) : d^2 * a ≤ b := by
  rwa [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at h


private lemma comparison {a b d e C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d)
    (hC : 0 < C) (h₁ : d^2 * a ≤ C) (h₂ : d^2 * b ≤ C)
    (h₃ : d^2 * |a - b| ≤ C * e^2) :
    a^2 ≤ C^2 / d^4 ∧ b^2 ≤ C^2 / d^4 ∧
      |a^2 - b^2| ≤ 2 * C^2 * e^2 / d^4 := by
  have h4 : 0 < d^4 := by positivity
  refine ⟨(le_div_iff₀ h4).mpr ?_, (le_div_iff₀ h4).mpr ?_, (le_div_iff₀ h4).mpr ?_⟩
  · convert pow_le_pow_left₀ (by positivity) h₁ 2 using 1
    ring
  · convert pow_le_pow_left₀ (by positivity) h₂ 2 using 1
    ring
  · rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
    convert mul_le_mul (add_le_add h₁ h₂) h₃ (by positivity) (by positivity) using 1 <;> ring

private lemma estimates {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ e ∈ Icc (0:ℝ) 1, ∀ z : Plane × ℝ,
      fourth f e 0 z ≤ C^2 / (1 + |z.2| + ‖z.1‖)^4 ∧
      fourth f e (e^2) z ≤ C^2 / (1 + |z.2| + ‖z.1‖)^4 ∧
      |fourth f e 0 z - fourth f e (e^2) z| ≤
        2 * C^2 * e^2 / (1 + |z.2| + ‖z.1‖)^4 := by
  obtain ⟨K, B, A, hK, hB, hA, hs, hosc⟩ := spatial hf hc
  obtain ⟨C, hC, h⟩ := stable hK hB hA hs
  refine ⟨C, hC, ?_⟩
  rintro e he ⟨x,t⟩
  obtain ⟨q, hq, heq⟩ := hosc x t
  obtain ⟨hF, hΔ⟩ := h q hq e he x t
  have he2 : e ^ 2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ he.1 he.2 2⟩
  have h₁ := hF 0 ⟨le_rfl, zero_le_one⟩
  have h₂ := hF (e^2) he2
  have ht : 0 < 1 + |t| := by positivity
  have hr : 0 < (1 + |t| + ‖x‖) / (1 + |t|) := by positivity
  simp only [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_pow] at h₁ h₂ hΔ
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)] at hΔ
  have H := comparison (sq_nonneg _) (sq_nonneg _) (by positivity) hC
    (remove_time ht h₁) (remove_time ht h₂) (remove_time ht hΔ)
  simpa only [fourth, ← pow_mul, Nat.reduceMul] using H

end
end Osc64693


open Osc64693

theorem OMA.solution : type_of% @OMA.S_mo_64693.main := by
  intro R₁ _ f hf hsupport
  have hc : HasCompactSupport f := (isCompact_closedBall (0 : Plane) R₁).of_isClosed_subset
    (isClosed_tsupport _) (hsupport.trans Metric.ball_subset_closedBall)
  obtain ⟨C, hC, h⟩ := estimates hf hc
  let D := 2 * C^2
  let W := ∫ z, weight z
  have hD : 0 < D := by unfold D; positivity
  have hW : 0 ≤ W := integral_nonneg (fun _ => by unfold weight; positivity)
  have hsum : D ≤ D * (1 + W) := le_mul_of_one_le_right hD.le
    (le_add_of_nonneg_right hW)
  refine ⟨D * (1 + W), by positivity, ?_⟩
  intro e he he'
  have heI : e ∈ Icc (0:ℝ) 1 := ⟨he, he'⟩
  have hi {s : ℝ} (hb : ∀ z, fourth f e s z ≤ C^2 / (1 + |z.2| + ‖z.1‖)^4) :
      Integrable (fourth f e s) := by
    refine (integrable_weight.const_mul (C ^ 2)).mono'
      (fourth_continuous hf hc e s).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ fourth f e s z by unfold fourth; positivity)]
    exact (hb z).trans (compare_weight z (sq_nonneg _))
  have hi₀ := hi (s := 0) fun z => (h e heI z).1
  have hi₁ := hi (s := e^2) fun z => (h e heI z).2.1
  refine ⟨fun z => (h e heI z).2.2.trans ?_, hi₀, hi₁, ?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))
      (by positivity)
  rw [← integral_sub hi₀ hi₁, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, (D * e^2) * weight z := by
      apply norm_integral_le_of_norm_le (integrable_weight.const_mul (D * e^2))
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs]
      exact (h e heI z).2.2.trans (compare_weight z (by positivity))
    _ ≤ D * (1 + W) * e^2 := by
      rw [integral_const_mul]
      change (D * e^2) * W ≤ _
      nlinarith [mul_nonneg hD.le (sq_nonneg e)]
