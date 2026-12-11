import OMAReductions.R_wp_fujita_conjecture_R1_H1_R1

-- Step wp-fujita-conjecture.R1.H1.R1.H3
-- Credit: @MMexicann

/-!
# Joint analyticity from holomorphy on complex lines

We use the polydisc proof of the continuous case of Hartogs' theorem.
With all coordinates on their boundary circles the values form a single
element of a Banach algebra of continuous functions. One coordinate at a
time, apply the Cauchy formula in its circle-average form. The Cauchy
kernel varies analytically by inversion in this algebra, and averaging
is a fixed bounded linear operator. At the end we evaluate at any point
of the product of circles.
-/

namespace FujitaLines

noncomputable section

open Metric Set Filter
open scoped Topology

abbrev Edge (R : ℝ) := ↥(sphere (0 : ℂ) R)
abbrev Tor (n : ℕ) (R : ℝ) := Fin n → Edge R

lemma average_exists {R : ℝ} (hR : 0 < R) :
    ∃ L : C(Edge R, ℂ) →L[ℂ] ℂ, ∀ (g : C(Edge R, ℂ)) (f : ℂ → ℂ),
      (∀ w : Edge R, g w = f w) → L g = Real.circleAverage f 0 R := by
  classical
  let e : C(Edge R, ℂ) → ℂ → ℂ := fun g z ↦
    if hz : z ∈ sphere (0 : ℂ) R then g ⟨z, hz⟩ else 0
  have onEdge (g : C(Edge R, ℂ)) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      e g z = g ⟨z, hz⟩ := dif_pos hz
  have hc (g : C(Edge R, ℂ)) : ContinuousOn (e g) (sphere (0 : ℂ) R) := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun w : Edge R => e g w)
    have he : (fun w : Edge R => e g w) = (g : Edge R → ℂ) := by
      funext w
      exact onEdge g w w.property
    rw [he]
    exact g.continuous
  have hint (g : C(Edge R, ℂ)) : CircleIntegrable (e g) 0 R :=
    (hc g).circleIntegrable hR.le
  let A : C(Edge R, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g ↦ Real.circleAverage (e g) 0 R
      map_add' := by
        intro g h
        refine Eq.trans ?_ (Real.circleAverage_fun_add (hint g) (hint h))
        apply Real.circleAverage_congr_sphere
        rw [abs_of_pos hR]
        intro z hz
        simp only [onEdge (g + h) z hz, onEdge g z hz, onEdge h z hz, ContinuousMap.add_apply]
      map_smul' := by
        intro c g
        change Real.circleAverage (e (c • g)) 0 R = c • Real.circleAverage (e g) 0 R
        rw [← Real.circleAverage_fun_smul]
        apply Real.circleAverage_congr_sphere
        rw [abs_of_pos hR]
        intro z hz
        simp only [onEdge (c • g) z hz, onEdge g z hz, ContinuousMap.smul_apply] }
  have hnorm (g : C(Edge R, ℂ)) : ‖A g‖ ≤ 1 * ‖g‖ := by
    change ‖Real.circleAverage (e g) 0 R‖ ≤ 1 * ‖g‖
    rw [one_mul]
    refine Real.norm_circleAverage_le_circleAverage_norm.trans ?_
    apply Real.circleAverage_mono_on_of_le_circle ((hc g).norm.circleIntegrable hR.le)
    rw [abs_of_pos hR]
    intro z hz
    rw [onEdge g z hz]
    exact g.norm_coe_le_norm _
  refine ⟨A.mkContinuous 1 hnorm, ?_⟩
  intro g f hgf
  change Real.circleAverage (e g) 0 R = Real.circleAverage f 0 R
  apply Real.circleAverage_congr_sphere
  rw [abs_of_pos hR]
  intro z hz
  exact (onEdge g z hz).trans (hgf ⟨z, hz⟩)

lemma operator_exists {n : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin n) :
    ∃ A : C(Tor n R, ℂ) →L[ℂ] C(Tor n R, ℂ),
      ∀ (g : C(Tor n R, ℂ)) (w : Tor n R) (f : ℂ → ℂ),
        (∀ u : Edge R, g (Function.update w i u) = f u) →
        A g w = Real.circleAverage f 0 R := by
  obtain ⟨L, hL⟩ := average_exists hR
  let upd : C(Tor n R × Edge R, Tor n R) :=
    ⟨fun p ↦ Function.update p.1 i p.2, continuous_update (A := fun _ : Fin n ↦ Edge R) i⟩
  let cur : C(Tor n R × Edge R, ℂ) →L[ℂ] C(Tor n R, C(Edge R, ℂ)) :=
    { toFun := ContinuousMap.curry
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := ContinuousMap.continuous_curry }
  refine ⟨(L.compLeftContinuous ℂ (Tor n R)).comp
    (cur.comp (ContinuousMap.compCLM ℂ ℂ upd)), ?_⟩
  intro g w f hf
  exact hL ((g.comp upd).curry w) f hf

lemma kernel_exists {n : ℕ} (c : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (i : Fin n) :
    ∃ K : (Fin n → ℂ) → C(Tor n R, ℂ), AnalyticAt ℂ K c ∧
      ∀ z ∈ ball c R, ∀ w : Tor n R,
        K z w = (w i : ℂ) / ((w i : ℂ) - (z i - c i)) := by
  let p : C(Tor n R, ℂ) :=
    ⟨fun w => (w i : ℂ), continuous_subtype_val.comp (continuous_apply i)⟩
  let L : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  let T : ℂ →L[ℂ] C(Tor n R, ℂ) := ContinuousLinearMap.const (R := ℂ) (Tor n R)
  let d : (Fin n → ℂ) → C(Tor n R, ℂ) := fun z => p - T (L z - c i)
  have hu (z : Fin n → ℂ) (hz : z ∈ ball c R) : IsUnit (d z) := by
    refine (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun w => ?_
    change (w i : ℂ) - (z i - c i) ≠ 0
    have hsmall : ‖z i - c i‖ < R := by
      rw [← dist_eq_norm]
      exact lt_of_le_of_lt (dist_le_pi_dist z c i) (mem_ball.mp hz)
    have hb : ‖(w i : ℂ)‖ = R := by
      simpa only [dist_zero_right] using (mem_sphere.mp (w i).property)
    exact sub_ne_zero.mpr fun e =>
      (ne_of_lt hsmall) ((congrArg (fun t : ℂ => ‖t‖) e.symm).trans hb)
  have hL : AnalyticAt ℂ (fun z => L z - c i) c :=
    (L.analyticAt c).sub analyticAt_const
  have hd : AnalyticAt ℂ d c :=
    (analyticAt_const (v := p)).sub ((T.analyticAt (L c - c i)).comp (f := fun z ↦ L z - c i) hL)
  have hinv : AnalyticAt ℂ Ring.inverse (d c) :=
    analyticAt_inverse (𝕜 := ℂ) (hu c (mem_ball_self hR)).unit
  have hkernel : AnalyticAt ℂ (fun z => Ring.inverse (d z)) c := hinv.comp hd
  refine ⟨fun z => p * Ring.inverse (d z), (analyticAt_const (v := p)).mul hkernel, ?_⟩
  intro z hz w
  let ev : C(Tor n R, ℂ) →* ℂ := (Pi.evalMonoidHom _ w).comp ContinuousMap.coeFnMonoidHom
  have he : Ring.inverse (d z) w = ((w i : ℂ) - (z i - c i))⁻¹ :=
    ((hu z hz).map_ringInverse ev).trans (Ring.inverse_eq_inv _)
  exact (congrArg (fun t : ℂ => (w i : ℂ) * t) he).trans (div_eq_mul_inv _ _).symm

variable {n : ℕ} {U : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → ℂ}
  {c : Fin n → ℂ} {R : ℝ}

/-- The restriction to a translated coordinate disc is holomorphic
wherever the whole closed disc is in the domain. -/
lemma slice_diff (hd : ∀ z ∈ U, ∀ v : Fin n → ℂ,
    DifferentiableAt ℂ (fun t : ℂ ↦ f (z + t • v)) 0)
    (b : Fin n → ℂ) (i : Fin n) (p : ℂ)
    (hU : ∀ u ∈ closedBall (0 : ℂ) R, Function.update b i (p + u) ∈ U) :
    DifferentiableOn ℂ (fun u : ℂ ↦ f (Function.update b i (p + u)))
      (closedBall (0 : ℂ) R) := by
  intro u hu
  let v : Fin n → ℂ := Pi.single i 1
  let y := Function.update b i (p + u)
  have he (t : ℂ) : y + (t - u) • v = Function.update b i (p + t) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [y, v]
    · simp [y, v, hj]
  have hl : DifferentiableAt ℂ (fun s : ℂ ↦ f (y + s • v)) (u - u) := by
    rw [sub_self]
    exact hd y (hU u hu) v
  have hh : DifferentiableAt ℂ (fun t : ℂ ↦ t - u) u :=
    differentiableAt_id.sub_const _
  have hline := hl.comp (f := fun t : ℂ ↦ t - u) u hh
  have heq : (fun s : ℂ ↦ f (y + s • v)) ∘ (fun t ↦ t - u) =
      fun t ↦ f (Function.update b i (p + t)) := by
    funext t
    exact congrArg f (he t)
  rw [heq] at hline
  exact hline.differentiableWithinAt

/-- Coordinates in s have moved inside the polydisc. All others still
lie on their respective boundary circles. -/
def mixed (s : Finset (Fin n)) (c z : Fin n → ℂ) (w : Tor n R) : Fin n → ℂ :=
  fun i ↦ if i ∈ s then z i else c i + (w i : ℂ)

lemma mixed_le (s : Finset (Fin n)) (hR : 0 < R)
    {z : Fin n → ℂ} (hz : z ∈ ball c R) (w : Tor n R) (i : Fin n) :
    dist (mixed s c z w i) (c i) ≤ R := by
  unfold mixed
  split
  · exact (dist_le_pi_dist z c i).trans (mem_ball.mp hz).le
  · rw [dist_eq_norm, add_sub_cancel_left]
    simpa only [dist_zero_right] using (mem_sphere.mp (w i).property).le

lemma integral_step (hd : ∀ z ∈ U, ∀ v : Fin n → ℂ,
    DifferentiableAt ℂ (fun t : ℂ ↦ f (z + t • v)) 0)
    (hR : 0 < R) (hc : closedBall c R ⊆ U)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    {z : Fin n → ℂ} (hz : z ∈ ball c R) (w : Tor n R)
    (g : C(Tor n R, ℂ))
    (hg : ∀ u : Tor n R, g u = (u i : ℂ) / ((u i : ℂ) - (z i - c i)) *
      f (mixed s c z u))
    (A : C(Tor n R, ℂ) →L[ℂ] C(Tor n R, ℂ))
    (hA : ∀ (h : C(Tor n R, ℂ)) (v : Tor n R) (F : ℂ → ℂ),
      (∀ u : Edge R, h (Function.update v i u) = F u) → A h v = Real.circleAverage F 0 R) :
    A g w = f (mixed (insert i s) c z w) := by
  let b := mixed s c z w
  let F : ℂ → ℂ := fun u ↦ f (Function.update b i (c i + u))
  have inU (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) R) :
      Function.update b i (c i + u) ∈ U := by
    apply hc
    apply mem_closedBall.mpr
    apply (dist_pi_le_iff hR.le).mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, dist_eq_norm, add_sub_cancel_left]
      simpa only [dist_zero_right] using mem_closedBall.mp hu
    · rw [Function.update_of_ne hj]
      exact mixed_le s hR hz w j
  have hF : DiffContOnCl ℂ F (ball (0 : ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact ((slice_diff hd b i (c i) inU).mono closure_ball_subset_closedBall).diffContOnCl
  have hin : z i - c i ∈ ball (0 : ℂ) |R| := by
    rw [mem_ball, dist_zero_right, ← dist_eq_norm, abs_of_pos hR]
    exact (dist_le_pi_dist z c i).trans_lt (mem_ball.mp hz)
  have eq (u : Edge R) :
      mixed s c z (Function.update w i u) = Function.update b i (c i + (u : ℂ)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [mixed, hi]
    · simp [b, mixed, hj]
  have interior : Function.update b i (c i + (z i - c i)) = mixed (insert i s) c z w := by
    funext j
    by_cases hj : j = i
    · subst j; simp [mixed]
    · simp [b, mixed, hj]
  refine (hA g w _ ?_).trans ((hF.circleAverage_smul_div hin).trans (congrArg f interior))
  intro u
  rw [hg, eq, Function.update_self, sub_zero, smul_eq_mul]

lemma partial_analytic (hd : ∀ z ∈ U, ∀ v : Fin n → ℂ,
    DifferentiableAt ℂ (fun t : ℂ ↦ f (z + t • v)) 0)
    (hf : ContinuousOn f U) (hR : 0 < R) (hc : closedBall c R ⊆ U)
    (s : Finset (Fin n)) :
    ∃ G : (Fin n → ℂ) → C(Tor n R, ℂ), AnalyticAt ℂ G c ∧
      ∀ z ∈ ball c R, ∀ w : Tor n R, G z w = f (mixed s c z w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let b : Tor n R → Fin n → ℂ := fun w i ↦ c i + (w i : ℂ)
    have hb : Continuous b := continuous_pi fun i =>
      continuous_const.add (continuous_subtype_val.comp (continuous_apply i))
    have he (z : Fin n → ℂ) (w : Tor n R) : b w = mixed ∅ c z w := by
      funext i
      simp [mixed, b]
    have hm : MapsTo b univ U := by
      intro w _
      rw [he c w]
      exact hc (mem_closedBall.mpr ((dist_pi_le_iff hR.le).mpr
        (mixed_le ∅ hR (mem_ball_self hR) w)))
    have hcont : Continuous (fun w ↦ f (b w)) :=
      continuousOn_univ.mp (hf.comp hb.continuousOn hm)
    refine ⟨fun _ ↦ ⟨_, hcont⟩, analyticAt_const, ?_⟩
    intro z _ w
    exact congrArg f (he z w)
  | @insert i s hi ih =>
    obtain ⟨G, hG, eG⟩ := ih
    obtain ⟨K, hK, eK⟩ := kernel_exists c hR i
    obtain ⟨A, hA⟩ := operator_exists hR i
    refine ⟨fun z ↦ A (K z * G z),
      (A.analyticAt _).comp (f := fun z ↦ K z * G z) (hK.mul hG), ?_⟩
    intro z hz w
    refine integral_step hd hR hc s i hi hz w (K z * G z) ?_ A hA
    intro u
    change K z u * G z u = _
    rw [eK z hz u, eG z hz u]

end
end FujitaLines

open FujitaLines Metric Set Filter
open scoped Topology

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R1_H1_R1.H3 := by
  intro n U ho f hf hd c hcu
  obtain ⟨R, hR, hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hcu)
  obtain ⟨G, hG, eg⟩ := partial_analytic hd hf hR hc Finset.univ
  let w : Tor n R := fun _ ↦ ⟨(R : ℂ), by simp [mem_sphere, abs_of_pos hR]⟩
  let ev : C(Tor n R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ w
  apply ((ev.analyticAt (G c)).comp (f := G) hG).congr
  filter_upwards [Metric.ball_mem_nhds c hR] with z hz
  change G z w = f z
  rw [eg z hz w]
  exact congrArg f (funext fun j ↦ by simp [mixed])
