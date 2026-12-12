import OMAStatements.S_mo_511610

/-!
The domain-data case uses the observation in desk note 1977933. For the
smoothing criterion the key is a weighted telescope. If every velocity
were large, after i steps the accumulated cost would include h² i(i-1)L.
This is already impossible on a fixed time interval when L is large.
-/

open Filter Topology InnerProductSpace OMA.S_mo_511610
open scoped InnerProductSpace

namespace Reg511610

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : Graph H} {x y : H} {u v g : ℕ → H} {N : ℕ} {h : ℝ}

/-- Strong convergence of positions and bounded operator values suffice. -/
lemma in_domain [CompleteSpace H] (m : MaxMono G) (hu : Tendsto u atTop (𝓝 y))
    (hv : ∀ i, G (u i) (v i)) (M : ℝ) (hb : ∀ i, ‖v i‖ ≤ M) :
    ∃ b, G y b := by
  let D : ℕ → WeakDual ℝ H := fun i => StrongDual.toWeakDual (toDual ℝ H (v i))
  have hc := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) M
  obtain ⟨p, _, hp⟩ := hc.exists_mapClusterPt (u := D) (f := atTop) (by
    apply Filter.le_principal_iff.mpr
    apply Filter.mem_map.mpr
    apply Filter.Eventually.of_forall
    intro i
    change toDual ℝ H (v i) ∈ Metric.closedBall (0 : StrongDual ℝ H) M
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hb i)
  refine ⟨(toDual ℝ H).symm (WeakDual.toStrongDual p), m.2 _ _ ?_⟩
  intro z b hz
  rw [inner_sub_left, toDual_symm_apply, WeakDual.toStrongDual_apply]
  by_contra! hneg
  obtain ⟨c, hc1, hc2⟩ := exists_between hneg
  have he : ∃ᶠ i in atTop, ⟪v i,y-z⟫_ℝ - ⟪b,y-z⟫_ℝ < c := by
    have Hc : Continuous (fun q : WeakDual ℝ H => q (y-z) - ⟪b,y-z⟫_ℝ) :=
      (WeakDual.eval_continuous (y-z)).sub continuous_const
    exact hp.frequently (p := fun q => q (y-z) - ⟪b,y-z⟫_ℝ < c)
      (Hc.continuousAt.eventually (gt_mem_nhds hc1))
  have ht : Tendsto (fun i => (M + ‖b‖) * ‖u i-y‖) atTop (𝓝 0) := by
    simpa using ((hu.sub_const y).norm.const_mul (M + ‖b‖))
  obtain ⟨i, hi, hi'⟩ := (he.and_eventually (ht.eventually (gt_mem_nhds (neg_pos.mpr hc2)))).exists
  have hi'' := (real_inner_le_norm (v i - b) (u i-y)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_left (hb i) _)) (norm_nonneg _))
  have hm := m.1 _ _ _ _ (hv i) hz
  rw [show u i - z = (u i-y)+(y-z) by abel, inner_add_right, inner_sub_left (v i) b (y-z)] at hm
  change (M + ‖b‖) * ‖u i-y‖ < -c at hi'
  linarith only [hm, hi, hi', hi'']

lemma speed {a b r s : H} (hh : 0 < h) (e : x = y + h • (b-s))
    (hmon : 0 ≤ ⟪a-b,x-y⟫_ℝ) : ‖b-s‖ ≤ ‖a-r‖ + ‖s-r‖ := by
  rw [e, add_sub_cancel_left, real_inner_smul_right] at hmon
  have ho : 0 ≤ ⟪a-b,b-s⟫_ℝ := nonneg_of_mul_nonneg_right hmon hh
  have hd : ‖b-s‖ ^ 2 ≤ ‖a-s‖ * ‖b-s‖ := by
    have hb := real_inner_le_norm (a-s) (b-s)
    rw [show a-s = a-b + (b-s) by abel, inner_add_left, real_inner_self_eq_norm_sq, show a-b+(b-s) = a-s by abel] at hb
    linarith
  have ht : ‖a-s‖ ≤ ‖a-r‖ + ‖r-s‖ := by simpa only [dist_eq_norm] using dist_triangle a r s
  rw [norm_sub_rev r s] at ht
  by_cases h0 : 0 < ‖b-s‖
  · rw [pow_two] at hd
    exact (le_of_mul_le_mul_right hd h0).trans ht
  · exact (le_of_not_gt h0).trans (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- The norm of discrete velocity minus accumulated variation cannot grow. -/
lemma propagate (m : MaxMono G) (hh : 0 < h) (d : Mesh G x h N u v g)
    (W : ℕ → ℝ) (hw : ∀ i < N, ‖g (i+1)-g i‖ ≤ W (i+1) - W i)
    {i : ℕ} (hi : i ≤ N) (hg : G (u i) (v i)) :
    ‖v N - g N‖ - W N ≤ ‖v i - g i‖ - W i := by
  suffices ∀ j, i ≤ j → j ≤ N →
      G (u j) (v j) ∧ ‖v j - g j‖ - W j ≤ ‖v i - g i‖ - W i from
    (this N hi le_rfl).2
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => exact fun _ => ⟨hg, le_rfl⟩
  | succ k hk ih =>
    intro hkN
    obtain ⟨hp, he⟩ := d.2 k hkN
    obtain ⟨hg', hl⟩ := ih (Nat.le_of_succ_le hkN)
    have hstep := speed (r := g k) hh he (m.1 _ _ _ _ hg' hp)
    exact ⟨hp, by linarith only [hl, hw k hkN, hstep]⟩


lemma telescope (D P : ℕ → ℝ) (C L : ℝ) (hh : 0 < h)
    (rad : ∀ i < N, D (i+1) + 2*h*P (i+1) ≤ D i + 2*h*C)
    (dec : ∀ i < N, 0 < i → P (i+1) + h*L ≤ P i) :
    D N + 2*h*N*P N + h^2*N*((N:ℝ)-1)*L ≤ D 0 + 2*h*N*C := by
  induction N with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => rad i (by omega)) (fun i hi => dec i (by omega))
    have step : 2*h*k*(P (k+1) + h*L) ≤ 2*h*k*P k := by
      by_cases hk : k = 0
      · simp [hk]
      exact mul_le_mul_of_nonneg_left (dec k (by omega) (by omega)) (by positivity)
    push_cast
    linarith only [prev, step, rad k (by omega)]

lemma small_value (he : EnergyTest G) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (x : H) :
    ∃ K : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ h : ℝ, 0 < h → h*N = t →
      ∀ u v g, Mesh G x h N u v g → (∀ i ≤ N, ‖g i‖ ≤ R) →
        ∃ i, 0 < i ∧ i ≤ N ∧ ‖v i‖ ≤ K := by
  obtain ⟨E,z,C,rad,dec⟩ := he R hR
  obtain ⟨L, hL⟩ := exists_gt (max 0 ((‖x-z‖^2 + 2*t*C)*2 / t^2))
  obtain ⟨K,hK⟩ := dec L
  refine ⟨K, ?_⟩
  intro N hN h hh ht' u v g d hg
  by_contra! hbig
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hL0 := (le_max_left _ _).trans_lt hL
  have hLt := (div_lt_iff₀ (show 0 < t^2 by positivity)).mp ((le_max_right _ _).trans_lt hL)
  have D : ∀ i < N, ‖u (i+1)-z‖^2 + 2*h*E (u (i+1)) ≤ ‖u i-z‖^2 + 2*h*C := by
    intro i hi
    obtain ⟨hm,hd⟩ := d.2 i hi
    have hr := (rad _ _ hm).2 _ (hg _ hi)
    have hh2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*h by positivity)
    rw [hd, add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      real_inner_comm (v (i+1) - g (i+1))]
    linarith only [hh2, sq_nonneg ‖h • (v (i+1) - g (i+1))‖]
  have P : ∀ i < N, 0 < i → E (u (i+1)) + h*L ≤ E (u i) := by
    intro i hi hi0
    obtain ⟨hm,hd⟩ := d.2 i hi
    obtain ⟨a,hs,ha⟩ := hK _ _ hm (hbig _ (by omega) hi)
    have hj : G (u i) (v i) := by
      simpa only [Nat.sub_add_cancel hi0] using (d.2 (i-1) (by omega)).1
    have hb := hs _ _ hj
    rw [hd, add_sub_cancel_left, real_inner_smul_right, inner_sub_right] at hb
    have hga := (real_inner_le_norm a (g (i+1))).trans
      (mul_le_mul_of_nonneg_left (hg _ hi) (norm_nonneg _))
    have hl : L ≤ ⟪a,v (i+1)⟫_ℝ - ⟪a,g (i+1)⟫_ℝ := by linarith only [ha,hga]
    rw [hd]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hl hh.le) _).trans hb
  have hteles := telescope (fun i => ‖u i-z‖^2) (fun i => E (u i)) C L hh D P
  rw [d.1, mul_assoc (2:ℝ) h (N:ℝ), ht'] at hteles
  have hu : G (u N) (v N) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ N by omega)] using (d.2 (N-1) (by omega)).1
  have hcost : 0 ≤ 2*t*E (u N) := mul_nonneg (by positivity) (rad _ _ hu).1
  rw [← ht'] at hLt
  have hgap := mul_nonneg (show 0 ≤ h^2 * (N:ℝ) * L by positivity) (sub_nonneg.mpr hn)
  rw [← ht'] at hcost hteles
  linarith only [hgap, hLt, hcost, hteles, sq_nonneg ‖u N-z‖]

lemma bounded_speed (m : MaxMono G) (hx : (∃ b, G x b) ∨ EnergyTest G)
    {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    ∃ M : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ h : ℝ, 0 < h → h*N = t →
      ∀ u v g, Mesh G x h N u v g → ∀ W : ℕ → ℝ,
      (∀ i ≤ N, 0 ≤ W i ∧ W i ≤ R ∧ ‖g i‖ ≤ R) →
      (∀ i < N, ‖g (i+1)-g i‖ ≤ W (i+1)-W i) → ‖v N‖ ≤ M := by
  have aux : ∃ K : ℝ, ∀ (N : ℕ), 2 ≤ N → ∀ h : ℝ, 0 < h → h*N = t →
      ∀ u v g, Mesh G x h N u v g → (∀ i ≤ N, ‖g i‖ ≤ R) →
        ∃ i, 0 < i ∧ i ≤ N ∧ ‖v i‖ ≤ K := by
    rcases hx with ⟨b,hb⟩ | he
    · refine ⟨‖b‖ + 2*R, ?_⟩
      intro N hN h hh _ u v g d hg
      have h1 : 1 ≤ N := by omega
      obtain ⟨hG,hu⟩ := d.2 0 h1
      rw [d.1] at hu
      have hv := speed (r := g 1) hh hu (m.1 _ _ _ _ hb hG)
      simp only [sub_self, norm_zero, add_zero] at hv
      have hd := norm_sub_le b (g 1)
      have hd' := norm_add_le (v 1-g 1) (g 1)
      rw [sub_add_cancel] at hd'
      exact ⟨1, Nat.one_pos, h1, by linarith only [hd',hd,hv,hg 1 h1]⟩
    · exact small_value he ht hR x
  obtain ⟨K,hK⟩ := aux
  refine ⟨K+3*R, ?_⟩
  intro N hN h hh he u v g d W hW hw
  obtain ⟨i,hi,hiN,hb⟩ := hK N hN h hh he u v g d (fun j hj => (hW j hj).2.2)
  have hg : G (u i) (v i) := by
    simpa only [Nat.sub_add_cancel hi] using (d.2 (i-1) (by omega)).1
  have hp := propagate m hh d W hw hiN hg
  have hn := norm_add_le (v N - g N) (g N)
  rw [sub_add_cancel] at hn
  obtain ⟨_,hWN,hgN⟩ := hW N le_rfl
  obtain ⟨hWi,_,hgi⟩ := hW i hiN
  linarith only [hp, hb, hn, hWN, hgN, hWi, hgi, norm_sub_le (v i) (g i)]

end Reg511610

namespace Reg511610

open OMA.S_mo_511610
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A strongly convex subgradient graph and a compatible perturbation.
The supporting inequality is only needed on the domain of A. Thus E may
be assigned arbitrary real values outside the domain of the potential. -/
lemma strongly_convex_graph {A B : Graph H} (E : H → ℝ) {κ M : ℝ}
    (hκ : 0 < κ) (hM : 0 ≤ M) (hE : E 0 = 0) (hA : A 0 0)
    (hconv : ∀ x a y c, A x a → A y c →
      E x + ⟪a,y-x⟫_ℝ + κ * ‖y-x‖^2 ≤ E y)
    (hB : ∀ x b, B x b → 0 ≤ ⟪b,x⟫_ℝ)
    (hpair : ∀ x a b, A x a → B x b → 0 ≤ ⟪a,b⟫_ℝ)
    (hbound : ∀ x a b, A x a → B x b → ‖b‖ ≤ M * (1 + ‖a‖)) :
    EnergyTest (graphSum A B) := by
  intro R hR
  refine ⟨E, 0, R^2 / (4*κ), ?_, ?_⟩
  · rintro x _ ⟨a, b, ha, hb, rfl⟩
    constructor
    · have h := hconv 0 0 x a hA ha
      simp only [hE, inner_zero_left, sub_zero, zero_add] at h
      exact le_trans (by positivity) h
    intro r hr
    have hu := hconv x a 0 0 ha hA
    simp only [hE, zero_sub, norm_neg, inner_neg_right] at hu
    have hrx := (real_inner_le_norm r x).trans
      (mul_le_mul_of_nonneg_right hr (norm_nonneg x))
    have hy : R * ‖x‖ ≤ R^2 / (4*κ) + κ * ‖x‖^2 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (2*κ*‖x‖ - R)]
    rw [sub_zero, inner_sub_left, inner_add_left]
    linarith only [hu, hB x b hb, hrx, hy]
  · intro L
    let D := R + 1 + max L 0
    refine ⟨D + M * (1 + D), ?_⟩
    rintro x _ ⟨a, b, ha, hb, rfl⟩ hlarge
    have hD : D < ‖a‖ := by
      by_contra! h
      apply hlarge.not_ge
      exact (norm_add_le a b).trans (add_le_add h ((hbound x a b ha hb).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hM)))
    refine ⟨a, ?_, ?_⟩
    · rintro y _ ⟨c, d, hc, _, rfl⟩
      exact (le_add_of_nonneg_right (by positivity)).trans (hconv x a y c ha hc)
    rw [inner_add_right, real_inner_self_eq_norm_sq]
    dsimp [D] at hD
    have h1 : R + 1 ≤ ‖a‖ := by linarith only [hD, le_max_right L 0]
    have h2 : L ≤ ‖a‖ := by linarith only [hD, hR, le_max_left L 0]
    nlinarith only [hpair x a b ha hb, h2, mul_le_mul_of_nonneg_right h1 (norm_nonneg a)]

end Reg511610


theorem OMA.solution : type_of% @OMA.S_mo_511610.main := by
  intro H _ _ _ A B m x hx f t ht hf y hy
  obtain ⟨V,hV⟩ := hf
  obtain ⟨u,v,hd,hu⟩ := hy
  let R := ‖f 0‖ + (V t - V 0)
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hV 0 t le_rfl ht.le le_rfl))
  obtain ⟨M,hM⟩ := Reg511610.bounded_speed m hx ht hR
  refine Reg511610.in_domain (v := fun n => v n (n+2)) m hu ?graph M ?bound
  case bound =>
    intro n
    let N := n + 2
    let h := t / ((n:ℝ)+2)
    have hh : 0 < h := by unfold h; positivity
    have e : h * N = t := by
      unfold h N
      push_cast
      exact div_mul_cancel₀ _ (by positivity)
    have he : (N:ℝ) * h = t := (mul_comm _ _).trans e
    have hi : ∀ i : ℕ, i ≤ N → (i:ℝ) * h ≤ t := fun i hi =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh.le).trans_eq he
    refine hM N (by omega) h hh e (u n) (v n) (fun i => f (i*h)) (hd n)
      (fun i => V (i*h) - V 0) ?_ ?_
    · intro i hiN
      have h0 := hV 0 (i*h) le_rfl (by positivity) (hi i hiN)
      have h1 := hV (i*h) t (by positivity) (hi i hiN) le_rfl
      have ht' := norm_add_le (f (i*h) - f 0) (f 0)
      rw [sub_add_cancel] at ht'
      dsimp only [R]
      exact ⟨(norm_nonneg _).trans h0, by linarith [norm_nonneg (f t - f (i*h)), norm_nonneg (f 0)],
        by linarith [norm_nonneg (f t - f (i*h))]⟩
    · intro i hiN
      have Hs := hV (i*h) (((i+1:ℕ):ℝ)*h) (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hh.le) (hi _ hiN)
      linarith only [Hs]
  case graph => exact fun n => ((hd n).2 (n+1) (Nat.lt_succ_self _)).1
