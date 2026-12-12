import OMAStatements.S_mo_106255

-- Problem: Some constants in Martingale Stein inequality
-- Source: https://mathoverflow.net/questions/106255
-- Credit: @MMexicann
-- Earlier desk notes 461445 and 464581 by @rautej1 discuss interpolation
-- and a two-atom lower estimate. We give direct real-variable upper bounds.

/-!
At p = 2(1+h), write S for the total sum of projected squares, W for
the sum up to and including the present term, and V for the preceding sum.
In the tangent inequality for the p-th moment, replace the weight S^h
by W^h in the linear term. This makes its expectation zero. Completing
a square charges at most
  32 h² S^h √S (√W - √V)
per term for this replacement. These errors telescope in every sample.
-/

open MeasureTheory OMA.S_mo_106255
open scoped ENNReal

namespace Stein106255

noncomputable section

lemma tangent {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 < h) :
    y^h * (y + (h+1) * (x-y)) ≤ x^h * x := by
  rcases hy.eq_or_lt with rfl | hy'
  · rw [Real.zero_rpow hh.ne', zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hx _) hx
  have ht := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ x/y - 1 by linarith [div_nonneg hx hy]) (show 1 ≤ h+1 by linarith)
  rw [show 1 + (x/y - 1) = x/y by ring, Real.div_rpow hx hy,
    Real.rpow_add_one' hx (by linarith), Real.rpow_add_one' hy (by linarith)] at ht
  have hm := (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hy' h) hy')).mp ht
  convert hm using 1
  field_simp


lemma fourth_root_pow {x : ℝ} (hx : 0 ≤ x) (h : ℝ) :
    (Real.sqrt (Real.sqrt x)) ^ (4*h) = x^h := by
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,
    Real.rpow_natCast_mul (Real.sqrt_nonneg _) 4, show (4:ℕ) = 2*2 by decide,
    pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

lemma weight_error {W S h : ℝ} (hw : 0 ≤ W) (hws : W ≤ S) (hh : 0 < h) :
    (S^h - W^h)^2 * Real.sqrt W ≤ 16*h^2*(S^h)^2 * Real.sqrt S := by
  have hs := hw.trans hws
  have ht := tangent (Real.sqrt_nonneg (Real.sqrt W))
    (Real.sqrt_nonneg (Real.sqrt S)) (show 0 < 4*h by positivity)
  rw [fourth_root_pow hw, fourth_root_pow hs] at ht
  have hd : 0 ≤ S^h - W^h := sub_nonneg.mpr (Real.rpow_le_rpow hw hws hh.le)
  have he : (S^h - W^h) * Real.sqrt (Real.sqrt W) ≤
      4*h*S^h * Real.sqrt (Real.sqrt S) := by
    linarith only [ht, show 0 ≤ h*S^h*Real.sqrt (Real.sqrt W) by positivity]
  have hsq := pow_le_pow_left₀ (mul_nonneg hd (Real.sqrt_nonneg _)) he 2
  rw [mul_pow, mul_pow (4*h*S^h), Real.sq_sqrt (Real.sqrt_nonneg W),
    Real.sq_sqrt (Real.sqrt_nonneg S)] at hsq
  linarith only [hsq]

lemma local_bound {S W V h : ℝ} (hs : 0 < S) (hv : 0 ≤ V) (hws : W ≤ S)
    (hh : 0 < h) (x u : ℝ) (hw : W = V + u^2) :
    2 * (W^h * u * (x-u)) ≤ S^h * (x^2-u^2) +
      32*h^2*S^h*Real.sqrt S*(Real.sqrt W - Real.sqrt V) := by
  have hvw : V ≤ W := by linarith [sq_nonneg u]
  have hw0 := hv.trans hvw
  have hroot := Real.sqrt_le_sqrt hvw
  have hu : u^2 ≤ 2 * Real.sqrt W * (Real.sqrt W - Real.sqrt V) := by
    nlinarith only [Real.sq_sqrt hv, Real.sq_sqrt hw0, hw,
      sq_nonneg (Real.sqrt W - Real.sqrt V)]
  have he : (S^h-W^h)^2 * u^2 ≤
      32*h^2*(S^h)^2*Real.sqrt S*(Real.sqrt W - Real.sqrt V) := by
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg (S^h-W^h))).trans
    linarith only [mul_le_mul_of_nonneg_right (weight_error hw0 hws hh) (sub_nonneg.mpr hroot)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hs h)
  linarith only [he, sq_nonneg (S^h*(x-u) + (S^h-W^h)*u)]

lemma enonneg (u : ℕ → ℝ) (n : ℕ) : 0 ≤ energy u n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma esucc (u : ℕ → ℝ) (n : ℕ) :
    energy u (n+1) = energy u n + (u n)^2 :=
  Finset.sum_range_succ _ _

lemma emono (u : ℕ → ℝ) : Monotone (energy u) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [esucc]
  exact le_add_of_nonneg_right (sq_nonneg _)

def cross (h : ℝ) (u x : ℕ → ℝ) (i : ℕ) : ℝ :=
  energy u (i+1) ^ h * u i * (x i - u i)

lemma accumulated {S h : ℝ} (hs : 0 < S) (hh : 0 < h) (u x : ℕ → ℝ)
    (n : ℕ) (hn : energy u n ≤ S) :
    2 * (∑ i ∈ Finset.range n, cross h u x i) ≤ S^h * (energy x n - energy u n) +
      32*h^2*S^h*Real.sqrt S*Real.sqrt (energy u n) := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    have hp := ih ((emono u (Nat.le_succ n)).trans hn)
    have hl := local_bound hs (enonneg u n) hn hh (x n) (u n) (esucc u n)
    rw [Finset.sum_range_succ, esucc x, show cross h u x n =
      energy u (n+1)^h * u n * (x n - u n) from rfl]
    linarith only [hp, hl, congrArg (fun z => S^h * z) (esucc u n)]
lemma deterministic {h : ℝ} (hh : 0 < h) (u x : ℕ → ℝ) (n : ℕ) :
    (1 - 32*(h+1)*h^2) * energy u n ^ (h+1) +
      (2*(h+1)) * (∑ i ∈ Finset.range n, cross h u x i) ≤ energy x n ^ (h+1) := by
  have hs := enonneg u n
  have hx := enonneg x n
  rw [Real.rpow_add_one' hs (by linarith), Real.rpow_add_one' hx (by linarith)]
  have he : 2 * (∑ i ∈ Finset.range n, cross h u x i) ≤
      energy u n ^ h * (energy x n - energy u n) + 32*h^2*energy u n ^ h*energy u n := by
    rcases hs.eq_or_lt with hz | hp
    · have hzero : (∑ i ∈ Finset.range n, cross h u x i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hle : i+1 ≤ n := Finset.mem_range.mp hi
        have h0 := le_antisymm ((emono u hle).trans hz.ge) (enonneg u (i+1))
        simp [cross, h0, Real.zero_rpow hh.ne']
      rw [hzero, ← hz, Real.zero_rpow hh.ne']
      simp
    · have ha := accumulated hp hh u x n le_rfl
      rwa [mul_assoc (32*h^2*energy u n ^ h), Real.mul_self_sqrt hs] at ha
  linarith only [tangent hx hs hh, mul_le_mul_of_nonneg_left he (show 0 ≤ h+1 by linarith)]

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def total (f : ℕ → Ω → ℝ) (n : ℕ) (z : Ω) : ℝ := energy (fun i => f i z) n

lemma moment {q : ℝ} (hq : 0 < q) {n : ℕ} {f : ℕ → Ω → ℝ}
    (hf : ∀ i < n, MemLp (f i) (ENNReal.ofReal (2*q)) μ) :
    Integrable (fun z => total f n z ^ q) μ := by
  have hs : MemLp (total f n) (ENNReal.ofReal q) μ := by
    apply memLp_finsetSum (Finset.range n) (f := fun i z => (f i z)^2)
    intro i hi
    have H := (hf i (Finset.mem_range.mp hi)).norm_rpow_div 2
    rw [mul_comm (2:ℝ), ENNReal.ofReal_mul hq.le, ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)] at H
    simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using H
  have he := hs.integrable_norm_rpow'
  have ha (z : Ω) : ‖total f n z‖ = total f n z :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (enonneg _ _))
  simp only [ha, ENNReal.toReal_ofReal hq.le] at he
  exact he

lemma term_le (u : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    (u i)^2 ≤ energy u n :=
  (show (u i)^2 ≤ energy u (i+1) by
    rw [esucc]; exact le_add_of_nonneg_left (enonneg _ _)).trans (emono u hi)

lemma term_bound {h : ℝ} (hh : 0 < h) {i n : ℕ} (hi : i < n) (u x : ℕ → ℝ) :
    |energy u (i+1) ^ h * u i * x i| ≤ energy u n ^ (h+1) + energy x n ^ (h+1) := by
  let S := max (energy u n) (energy x n)
  have hu : energy u n ≤ S := le_max_left _ _
  have hx : energy x n ≤ S := le_max_right _ _
  have hv := (enonneg u n).trans hu
  have hmul : |u i| * |x i| ≤ S := by
    nlinarith only [(term_le u hi).trans hu, (term_le x hi).trans hx,
      sq_abs (u i), sq_abs (x i), sq_nonneg (|u i| - |x i|)]
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (enonneg u (i+1)) h), mul_assoc]
  have hle := Real.rpow_le_rpow (enonneg u (i+1)) ((emono u hi).trans hu) hh.le
  apply (mul_le_mul hle hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (Real.rpow_nonneg hv _)).trans
  rw [← Real.rpow_add_one' hv (by linarith)]
  exact (max_choice (energy u n) (energy x n)).elim
    (fun e => by rw [show S = _ from e]; exact le_add_of_nonneg_right (Real.rpow_nonneg (enonneg x n) _))
    (fun e => by rw [show S = _ from e]; exact le_add_of_nonneg_left (Real.rpow_nonneg (enonneg u n) _))

omit [IsProbabilityMeasure μ] in
lemma adapted {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (f : ℕ → Ω → ℝ)
    (i : ℕ) (h : ℝ) :
    StronglyMeasurable[F i]
      (fun z => total (fun j => μ[f j | F j]) (i+1) z ^ h * (μ[f i | F i]) z) := by
  have hs : StronglyMeasurable[F i] (total (fun j => μ[f j | F j]) (i+1)) := by
    apply Finset.stronglyMeasurable_fun_sum (m := F i) (Finset.range (i+1))
      (f := fun k z => (μ[f k | F k]) z ^ 2)
    intro k hk
    have hk' : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    exact ((stronglyMeasurable_condExp (μ := μ) (f := f k) (m := F k)).mono (hF hk')).pow 2
  exact (hs.measurable.pow_const h).stronglyMeasurable.mul stronglyMeasurable_condExp

lemma one_exp {h : ℝ} (hh : 0 < h) : 1 ≤ ENNReal.ofReal (2*(h+1)) := by
  rw [ENNReal.one_le_ofReal]
  linarith

lemma cross_zero {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hle : ∀ i, F i ≤ m)
    {h : ℝ} (hh : 0 < h) (f : ℕ → Ω → ℝ) (n i : ℕ) (hi : i < n)
    (hf : ∀ k < n, MemLp (f k) (ENNReal.ofReal (2*(h+1))) μ) :
    let u := fun j => μ[f j | F j]
    let c := fun z => cross h (fun k => u k z) (fun k => f k z) i
    Integrable c μ ∧ (∫ z, c z ∂μ) = 0 := by
  intro u c
  have hp := one_exp hh
  have hu : ∀ k < n, MemLp (u k) (ENNReal.ofReal (2*(h+1))) μ :=
    fun k hk => (hf k hk).condExp hp
  let A := fun z => total u (i+1) z ^ h * u i z
  have ha : StronglyMeasurable[F i] A := adapted hF f i h
  have ha' := (ha.mono (hle i)).aestronglyMeasurable (μ := μ)
  have both (g : ℕ → Ω → ℝ) (hg : ∀ k < n, MemLp (g k) (ENNReal.ofReal (2*(h+1))) μ) :
      Integrable (A * g i) μ := by
    have H := (moment (show 0 < h+1 by linarith) hu).add (moment (by linarith) hg)
    apply H.mono' (ha'.mul (hg i hi).aestronglyMeasurable)
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    exact term_bound hh hi (fun k => u k z) (fun k => g k z)
  have hi₁ := both f hf
  have hi₂ := both u hu
  have he : (∫ z, (A * f i) z ∂μ) = ∫ z, (A * u i) z ∂μ := by
    rw [← integral_condExp (hle i)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ha hi₁ ((hf i hi).integrable hp))
  have hc : c = fun z => (A * f i) z - (A * u i) z := by
    funext z
    change A z * (f i z - u i z) = A z * f i z - A z * u i z
    exact mul_sub _ _ _
  rw [hc]
  exact ⟨hi₁.sub hi₂, by rw [integral_sub hi₁ hi₂, he, sub_self]⟩

lemma integrated {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hle : ∀ i, F i ≤ m)
    {h : ℝ} (hh : 0 < h) (f : ℕ → Ω → ℝ) (n : ℕ)
    (hf : ∀ k < n, MemLp (f k) (ENNReal.ofReal (2*(h+1))) μ) :
    let u := fun j => μ[f j | F j]
    let out := fun z => total u n z ^ (h+1)
    let inp := fun z => total f n z ^ (h+1)
    Integrable out μ ∧ Integrable inp μ ∧
      (1 - 32*(h+1)*h^2) * (∫ z, out z ∂μ) ≤ ∫ z, inp z ∂μ := by
  intro u out inp
  have hu : ∀ k < n, MemLp (u k) (ENNReal.ofReal (2*(h+1))) μ :=
    fun k hk => (hf k hk).condExp (one_exp hh)
  have ho : Integrable out μ := moment (by linarith) hu
  have hin : Integrable inp μ := moment (by linarith) hf
  let c := fun i z => cross h (fun k => u k z) (fun k => f k z) i
  have hc : ∀ i ∈ Finset.range n, Integrable (c i) μ :=
    fun i hi => (cross_zero hF hle hh f n i (Finset.mem_range.mp hi) hf).1
  have hz : (∫ z, ∑ i ∈ Finset.range n, c i z ∂μ) = 0 := by
    rw [integral_finsetSum _ hc]
    exact Finset.sum_eq_zero fun i hi =>
      (cross_zero hF hle hh f n i (Finset.mem_range.mp hi) hf).2
  have hv := ho.const_mul (1 - 32*(h+1)*h^2)
  have hw := (integrable_finsetSum _ hc).const_mul (2*(h+1))
  have hit : (∫ z, (1 - 32*(h+1)*h^2) * out z +
      2*(h+1) * (∑ i ∈ Finset.range n, c i z) ∂μ) ≤ ∫ z, inp z ∂μ :=
    integral_mono (hv.add hw) hin (fun z =>
      deterministic hh (fun k => u k z) (fun k => f k z) n)
  rw [integral_add hv hw, integral_const_mul, integral_const_mul, hz, mul_zero, add_zero] at hit
  exact ⟨ho, hin, hit⟩

def K (h : ℝ) : ℝ := 1 + 128*h^2

lemma one_K (h : ℝ) : 1 ≤ K h := le_add_of_nonneg_right (by positivity)

lemma estimate {F : ℕ → MeasurableSpace Ω} (hF : Monotone F) (hle : ∀ i, F i ≤ m)
    {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1/16) (p : ℝ) (hp : 1 ≤ p)
    (f : ℕ → Ω → ℝ) (n : ℕ)
    (hf : ∀ k < n, MemLp (f k) (ENNReal.ofReal (2*(h+1))) μ) :
    Bound μ p (K h)
      (fun z => total (fun j => μ[f j | F j]) n z ^ (h+1))
      (fun z => total f n z ^ (h+1)) := by
  obtain ⟨ho, hi, he⟩ := integrated hF hle hh f n hf
  let A := ∫ z, total (fun j => μ[f j | F j]) n z ^ (h+1) ∂μ
  let B := ∫ z, total f n z ^ (h+1) ∂μ
  have ha : 0 ≤ A := integral_nonneg fun z => Real.rpow_nonneg (enonneg _ _) _
  have hb : 0 ≤ B := integral_nonneg fun z => Real.rpow_nonneg (enonneg _ _) _
  have hd : 1/2 ≤ 1 - 32*(h+1)*h^2 := by
    have hsq : h^2 ≤ (1/16:ℝ)^2 := pow_le_pow_left₀ hh.le hsmall 2
    nlinarith only [mul_le_mul_of_nonneg_right (show h+1 ≤ 2 by linarith) (sq_nonneg h), hsq]
  have h2 : A ≤ 2*B := by linarith only [he, mul_le_mul_of_nonneg_right hd ha]
  have h3 : 32*(h+1)*h^2 * A ≤ 128*h^2 * B := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show h+1 ≤ 2 by linarith) (sq_nonneg h)) ha
    linarith only [hm, mul_le_mul_of_nonneg_left h2 (sq_nonneg h)]
  refine ⟨ho, hi, ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le (one_K h) hp) hb)
  change A ≤ (1 + 128*h^2)*B
  linarith only [he, h3]

lemma stein_bound {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/16) : Stein (2*(h+1)) (K h) := by
  intro Ω m μ hμ F hF hle n f hf
  simp only [show 2*(h+1)/2 = h+1 by ring]
  exact estimate hF hle hh hs _ (by linarith) f n hf

lemma pair_bound {h : ℝ} (hh : 0 < h) (hs : h ≤ 1/16) : Pair (h+1) (K h) := by
  intro Ω m μ hμ f g hf hg
  let F : ℕ → MeasurableSpace Ω := fun k => if k = 0 then ⊥ else m
  let x : ℕ → Ω → ℝ := fun k => if k = 0 then g else f
  have hF : Monotone F := by
    intro i j hij
    by_cases h0 : i = 0
    · simp [F, h0]
    · have h1 : j ≠ 0 := Nat.ne_of_gt ((Nat.pos_of_ne_zero h0).trans_le hij)
      simp [F, h0, h1]
  have hle (i : ℕ) : F i ≤ m := by unfold F; split <;> simp
  have hx : ∀ k < 2, MemLp (x k) (ENNReal.ofReal (2*(h+1))) μ := by
    intro k _
    unfold x
    split
    · exact hg
    · exact hf
  have H := estimate hF hle hh hs (h+1) (by linarith) x 2 hx
  have he : μ[f | m] =ᵐ[μ] f :=
    condExp_of_aestronglyMeasurable' le_rfl hf.aestronglyMeasurable
      (hf.integrable (one_exp hh))
  simp only [Bound, total, energy, Finset.sum_range_succ, Finset.sum_range_zero,
    F, x, ite_true, one_ne_zero, ite_false, condExp_bot, zero_add] at H
  have hout : (fun z => ((∫ y, g y ∂μ)^2 + (μ[f | m]) z ^ 2) ^ (h+1)) =ᵐ[μ]
      (fun z => (f z ^ 2 + (∫ y, g y ∂μ)^2) ^ (h+1)) := by
    filter_upwards [he] with z hz

    rw [hz, add_comm]
  have hin : (fun z => (g z ^ 2 + f z ^ 2) ^ (h+1)) =
      (fun z => (f z ^ 2 + g z ^ 2) ^ (h+1)) := by
    funext z
    rw [add_comm (g z ^ 2)]
  rw [hin, integrable_congr hout, integral_congr_ae hout] at H
  exact H

lemma small {M δ : ℝ} (hm : 0 < M) (hd : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/16 ∧ 2*h < δ ∧ K h < 1 + M*h := by
  obtain ⟨h,hh,ht⟩ := exists_between
    (show (0:ℝ) < min (1/16) (min (δ/2) (M/128)) by positivity)
  obtain ⟨h1,h2,h3⟩ := (lt_min_iff.mp ht).imp_right lt_min_iff.mp
  refine ⟨h, hh, h1.le, by linarith, ?_⟩
  unfold K
  linarith only [mul_lt_mul_of_pos_right h3 hh]

end
end Stein106255

open Stein106255

theorem OMA.solution : type_of% @OMA.S_mo_106255.main := by
  constructor
  · rintro ⟨M, δ, hm, hd, hl⟩
    obtain ⟨h, hh, hs, ht, hk⟩ := small hm hd
    have he := hl (2*(h+1)) (by linarith) (by linarith) (K h)
      (zero_le_one.trans (one_K h)) (stein_bound hh hs)
    linarith only [he, hk, mul_pos hm hh]
  · rintro ⟨M, δ, hm, hd, hl⟩
    obtain ⟨h, hh, hs, ht, hk⟩ := small hm hd
    have he := hl (h+1) (by linarith) (by linarith) (K h)
      (zero_le_one.trans (one_K h)) (pair_bound hh hs)
    linarith only [he, hk]
