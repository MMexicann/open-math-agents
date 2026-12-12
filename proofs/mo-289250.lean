import OMAStatements.S_mo_289250

-- Problem: Location of the endpoints of two parametric curves
-- Credit: @MMexicann

/-!
Put g = (A₁ - A₂)/(1-c), p = g' and M = A₂(1/2). If both endpoint
coordinates of curve 1 are at most those of curve 2, g and p start
nonnegative at t = 0. On the first half of the interval the second
curvature term forces positive acceleration of the gap. Beyond that
we bound a possible loss using both M and g. A finite family of
piecewise quadratic lower bounds then gives g(a)+(1/a-a)p(a)>0.
But the tangent line inequality for the second curve at t=a gives
the opposite inequality at t=1/a, its initial point.

Each table covers a closed interval of M values. The integer tests
check inequalities after clearing denominators, with downward rounding
permitted for lower bounds. No approximate evaluation of a curve enters
the proof. The interpolation between rows is justified by advance.
-/

namespace Curve289

structure Bounds (g p q : ℝ → ℝ) (a M : ℝ) : Prop where
  ha : 1/2 ≤ a
  ha1 : a ≤ 1
  hm : 0 < M
  hm1 : M ≤ 3/4
  dg : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt g (p t) (Set.Icc 0 a) t
  dp : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt p (q t) (Set.Icc 0 a) t
  cq : ContinuousOn q (Set.Icc 0 a)
  g0 : 0 ≤ g 0
  p0 : 0 ≤ p 0
  left : ∀ t ∈ Set.Icc 0 a, t ≤ 1/2 → 0 ≤ g t →
    (1/5) / (M + 1 - 2*t) ≤ q t
  mid : ∀ t ∈ Set.Icc 0 a, 1/2 ≤ t → (2*t-1)*(1+t^2) ≤ M → 0 ≤ g t →
    0 ≤ q t
  right : ∀ t ∈ Set.Icc 0 a, 1/2 ≤ t → 0 < g t →
    max (-((1-t)^2) / (5*t^2*g t)) (-(1-t^2)/(5*t^2*M)) ≤ q t

end Curve289

open OMA.S_mo_289250
namespace Curve289

private lemma speed_bound {A t c g : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hg : 0 ≤ g) (hB : 0 < A + 1 - 2*t) :
    speed (A + (1 - c)*g) t 1 c ≤ c * ((1/5)/(A + 1 - 2*t)) := by
  have hcg : 0 ≤ (1-c) * g := mul_nonneg (sub_nonneg.mpr hc1.le) hg
  have hden : (A + 1 - 2*t)/c ≤ (A + (1-c)*g + 1 - 2*t)/c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  unfold speed
  calc
    _ ≤ (1/5) / ((A + 1 - 2*t)/c) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hden.trans (le_max_right _ _))
    _ = _ := by field_simp

lemma slow {A M t c g : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : 0 ≤ g)
    (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) (ham : A ≤ M) (hB : 0 < A + 1 - 2*t) :
    (1 / 5) / (M + 1 - 2*t) ≤
      (speed A t c 1 - speed (A + (1 - c)*g) t 1 c) / (1 - c) := by
  have hp : A * t^2 / (c + t^2) ≤ A + 1 - 2*t := by
    apply (div_le_iff₀ (by positivity : 0 < c + t^2)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*t by linarith) (sq_nonneg t),
      mul_pos hc hB]
  have he : speed A t c 1 = (1/5)/(A + 1 - 2*t) := by
    simp only [speed, one_mul, div_one, max_eq_right hp]
  calc
    _ ≤ (1/5)/(A + 1 - 2*t) :=
      div_le_div_of_nonneg_left (by norm_num) hB (by linarith)
    _ ≤ _ := by
      apply (le_div_iff₀ (sub_pos.mpr hc1)).mpr
      rw [he]
      linarith only [speed_bound hc hc1 hg hB]

private lemma nonneg_diff {A t c g : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : 0 ≤ g)
    (hB : 0 < A + 1 - 2*t)
    (hp : A * t^2 / (c + t^2) ≤ (A + 1 - 2*t)/c) :
    0 ≤ (speed A t c 1 - speed (A + (1 - c)*g) t 1 c) / (1 - c) := by
  apply div_nonneg _ (sub_nonneg.mpr hc1.le)
  apply sub_nonneg.mpr
  refine (speed_bound hc hc1 hg hB).trans ?_
  have hb : A + 1 - 2*t ≤ (A + 1 - 2*t)/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [mul_pos (sub_pos.mpr hc1) hB]
  simp only [speed, one_mul, div_one]
  calc
    _ = (1/5) / ((A + 1 - 2*t)/c) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num)
      (lt_of_lt_of_le hB (le_max_right _ _)) (max_le hp hb)

lemma middle {A M t c g : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : 0 ≤ g)
    (ht : 1/2 ≤ t) (ht1 : t ≤ 1) (hm : 0 < M) (ha : M ≤ A)
    (hd : (2*t-1)*(1+t^2) ≤ M) :
    0 ≤ (speed A t c 1 - speed (A + (1 - c)*g) t 1 c) / (1 - c) := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < A := hm.trans_le ha
  have h1 : A * t^2 / (1 + t^2) ≤ A + 1 - 2*t := by
    rw [div_le_iff₀ (by positivity : 0 < 1 + t^2)]
    linarith
  have hB : 0 < A + 1 - 2*t := lt_of_lt_of_le (by positivity) h1
  apply nonneg_diff hc hc1 hg hB
  rw [le_div_iff₀ hc]
  apply le_trans _ h1
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : 0 < c+t^2)
    (by positivity : 0 < 1+t^2)]
  nlinarith only [mul_nonneg (mul_nonneg ha0.le (sq_nonneg t))
    (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hc1.le))]

private lemma speed_fast_floor {A t c g : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hg : 0 < g) (ht : 0 < t) (ha : 0 < A)
    (h : A + 1 - 2*t ≤ A * t^2 / (c + t^2)) :
    (t^2 * (A+g) - A) / (5*t^2*A*(A+g)) ≤
      (speed A t c 1 - speed (A + (1 - c)*g) t 1 c) / (1 - c) := by
  have hc' : 0 < 1 - c := sub_pos.mpr hc1
  have he : speed A t c 1 = (c + t^2) / (5 * A * t^2) := by
    simp only [speed, one_mul, div_one, max_eq_left h]
    field_simp
  have he' : speed (A + (1-c)*g) t 1 c ≤
      (1+c*t^2) / (5*(A + (1-c)*g)*t^2) := by
    unfold speed
    calc
      _ ≤ (1/5) / ((A+(1-c)*g)*t^2/(1+c*t^2)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_max_left _ _)
      _ = _ := by field_simp
  rw [he, le_div_iff₀ hc']
  refine le_trans ?_ (sub_le_sub_left he' _)
  have hpos : 0 < A + (1-c)*g := by positivity
  field_simp
  nlinarith only [show 0 ≤ (1-c) * c * g * (A*t^2 + g*(1+t^2)) from by positivity]

lemma fast {A M t c g : ℝ} (hc : 0 < c) (hc1 : c < 1) (hg : 0 < g)
    (ht : 1/2 ≤ t) (ht1 : t ≤ 1) (hm : 0 < M) (ha : M ≤ A) :
    max (-((1-t)^2) / (5*t^2*g)) (-(1-t^2)/(5*t^2*M)) ≤
      (speed A t c 1 - speed (A + (1 - c)*g) t 1 c) / (1 - c) := by
  have ht0 : 0 < t := by linarith
  have ha0 : 0 < A := hm.trans_le ha
  have ht2 : 0 ≤ 1 - t^2 := by nlinarith
  rcases le_total (A + 1 - 2*t) (A * t^2 / (c + t^2)) with h | h
  · refine le_trans ?_ (speed_fast_floor hc hc1 hg ht0 ha0 h)
    apply max_le
    · field_simp
      nlinarith only [sq_nonneg ((1-t)*A - t*g)]
    · field_simp
      nlinarith only [mul_nonneg (mul_nonneg ht2 (sub_nonneg.mpr ha)) (add_nonneg ha0.le hg.le),
        mul_nonneg hm.le hg.le]
  · have hB : 0 < A + 1 - 2*t := lt_of_lt_of_le (by positivity) h
    refine le_trans (b := 0) ?_ (nonneg_diff hc hc1 hg.le hB (h.trans ?_))
    · exact max_le (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht2) (by positivity))
    · rw [le_div_iff₀ hc]
      nlinarith only [mul_pos (sub_pos.mpr hc1) hB]

end Curve289

namespace Curve289

private lemma firstContact {h : ℝ → ℝ} {l r c : ℝ}
    (hc : ContinuousOn h (Set.Icc l r))
    (step : ∀ s ∈ Set.Icc l r, (∀ t ∈ Set.Ioo l s, c < h t) → c < h s) :
    ∀ s ∈ Set.Icc l r, c < h s := by
  intro s hs
  by_contra! hbad
  have hcpt : IsCompact {t ∈ Set.Icc l r | h t ≤ c} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_le hc continuousOn_const)
      (fun _ hx => hx.1)
  obtain ⟨x, hx⟩ := hcpt.exists_isLeast ⟨s, hs, hbad⟩
  apply not_lt_of_ge hx.1.2
  apply step x hx.1.1
  intro t ht
  by_contra! hle
  exact (not_le_of_gt ht.2) (hx.2 ⟨⟨ht.1.le, ht.2.le.trans hx.1.1.2⟩, hle⟩)

private lemma parabolaBound {g p q : ℝ → ℝ} {a l r u v k : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (ha : r ≤ a)
    (dg : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt g (p t) (Set.Icc 0 a) t)
    (dp : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt p (q t) (Set.Icc 0 a) t)
    (gu : u ≤ g l) (pv : v ≤ p l) (low : ∀ t ∈ Set.Ioo l r, k ≤ q t) :
    u + v * (r - l) + k * (r - l)^2 / 2 ≤ g r ∧ v + k * (r - l) ≤ p r := by
  have sub : Set.Icc l r ⊆ Set.Icc 0 a := Set.Icc_subset_Icc hl ha
  have d₁ : ∀ t ∈ Set.Icc l r, HasDerivWithinAt (fun x => p x - k * (x - l))
      (q t - k) (Set.Icc l r) t := by
    intro t ht
    have h := ((dp t (sub ht)).mono sub).sub
      (((hasDerivWithinAt_id t (Set.Icc l r)).sub_const l).const_mul k)
    rw [mul_one] at h
    exact h
  have m₁ : MonotoneOn (fun x => p x - k * (x - l)) (Set.Icc l r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => q t - k) (convex_Icc l r)
    · exact fun t ht => (d₁ t ht).continuousWithinAt
    · exact fun t ht => (d₁ t (interior_subset ht)).mono interior_subset
    · rw [interior_Icc]
      exact fun t ht => sub_nonneg.mpr (low t ht)
  have hp : ∀ t ∈ Set.Icc l r, v + k * (t - l) ≤ p t := by
    intro t ht
    have h := m₁ (Set.left_mem_Icc.mpr hlr) ht ht.1
    dsimp only at h
    linarith
  refine ⟨?_, hp r (Set.right_mem_Icc.mpr hlr)⟩
  have d₂ : ∀ t ∈ Set.Icc l r,
      HasDerivWithinAt (fun x => g x - (v * (x - l) + k * (x - l)^2 / 2))
        (p t - (v + k * (t - l))) (Set.Icc l r) t := by
    intro t ht
    have dt := (hasDerivWithinAt_id t (Set.Icc l r)).sub_const l
    convert ((dg t (sub ht)).mono sub).sub ((dt.const_mul v).add
      (((dt.pow 2).const_mul k).div_const 2)) using 1
    · rfl
    · simp only [id_eq]
      ring
  have m₂ : MonotoneOn (fun x => g x - (v * (x - l) + k * (x - l)^2 / 2)) (Set.Icc l r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => p t - (v + k * (t - l))) (convex_Icc l r)
    · exact fun t ht => (d₂ t ht).continuousWithinAt
    · exact fun t ht => (d₂ t (interior_subset ht)).mono interior_subset
    · exact fun t ht => sub_nonneg.mpr (hp t (interior_subset ht))
  have h := m₂ (Set.left_mem_Icc.mpr hlr) (Set.right_mem_Icc.mpr hlr) hlr
  dsimp only at h
  linarith

lemma propagate {g p q : ℝ → ℝ} {a l r u v k L : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (ha : r ≤ a)
    (dg : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt g (p t) (Set.Icc 0 a) t)
    (dp : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt p (q t) (Set.Icc 0 a) t)
    (gu : u ≤ g l) (pv : v ≤ p l)
    (bar : ∀ t ∈ Set.Icc l r, L < u + v * (t - l) + k * (t - l)^2 / 2)
    (low : ∀ t ∈ Set.Icc l r, L < g t → k ≤ q t) :
    u + v * (r - l) + k * (r - l)^2 / 2 ≤ g r ∧ v + k * (r - l) ≤ p r := by
  have sub : Set.Icc l r ⊆ Set.Icc 0 a := Set.Icc_subset_Icc hl ha
  have h : ∀ t ∈ Set.Icc l r, L < g t := by
    apply firstContact (fun t ht => ((dg t (sub ht)).mono sub).continuousWithinAt)
    intro s hs hprev
    apply lt_of_lt_of_le (bar s hs)
    refine (parabolaBound hl hs.1 (hs.2.trans ha) dg dp gu pv ?_).1
    exact fun t ht => low t ⟨ht.1.le, ht.2.le.trans hs.2⟩ (hprev t ht)
  exact parabolaBound hl hlr ha dg dp gu pv
    (fun t ht => low t (Set.Ioo_subset_Icc_self ht) (h t (Set.Ioo_subset_Icc_self ht)))

lemma startBound {g p q : ℝ → ℝ} {a l r k : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) (ha : r ≤ a)
    (dg : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt g (p t) (Set.Icc 0 a) t)
    (dp : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt p (q t) (Set.Icc 0 a) t)
    (gl : 0 ≤ g l) (pl : 0 ≤ p l)
    (low : ∀ t ∈ Set.Icc l r, 0 ≤ g t → k ≤ q t) (hk : 0 < k)
    (cq : ContinuousOn q (Set.Icc 0 a)) :
    g l + p l * (r - l) + k * (r - l)^2 / 2 ≤ g r ∧ p l + k * (r - l) ≤ p r := by
  have h : ∀ t ∈ Set.Icc l r, 0 < q t := by
    apply firstContact (cq.mono (Set.Icc_subset_Icc hl ha))
    intro s hs hprev
    apply lt_of_lt_of_le hk
    apply low s hs
    have h₀ := (parabolaBound hl hs.1 (hs.2.trans ha) dg dp gl pl
      (fun t ht => (hprev t ht).le)).1
    simpa using h₀
  refine parabolaBound hl hlr ha dg dp le_rfl le_rfl ?_
  intro s hs
  apply low s (Set.Ioo_subset_Icc_self hs)
  have h₀ := (parabolaBound hl hs.1.le (hs.2.le.trans ha) dg dp gl pl
    (fun t ht => (h t ⟨ht.1.le, ht.2.le.trans hs.2.le⟩).le)).1
  simpa using h₀

end Curve289

namespace Curve289

lemma lateBound {g p q : ℝ → ℝ} {a M m l r k L : ℝ} (B : Bounds g p q a M)
    (hm : m ≤ M) (hl : 1/2 ≤ l) (hr : r ≤ 1) (hk : k ≤ 0) (hL : 0 < L)
    (test : (k = 0 ∧ (2*r - 1)*(1 + r^2) ≤ m) ∨
      (-(5*k*l^2*L) ≥ (1-l)^2 ∨ -(5*k*l^2*m) ≥ (1-l^2)))
    (t : ℝ) (ht : t ∈ Set.Icc 0 a) (ht' : t ∈ Set.Icc l r)
    (hg : L < g t) : k ≤ q t := by
  have hlt : l ≤ t := ht'.1
  have htr : t ≤ r := ht'.2
  have ht0 : 0 < t := by linarith
  have ht2 : 1/2 ≤ t := hl.trans hlt
  have hgt : 0 < g t := hL.trans hg
  have hM : 0 < M := B.hm
  have hsq : l^2 ≤ t^2 := by nlinarith
  rcases test with ⟨rfl, htest⟩ | htest | htest
  · apply B.mid t ht ht2 _ hgt.le
    refine le_trans ?_ (htest.trans hm)
    exact mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
  · refine le_trans (le_trans ?_ (le_max_left _ _)) (B.right t ht ht2 hgt)
    rw [le_div_iff₀ (by positivity : 0 < 5*t^2*g t)]
    have hprod : 5*l^2*L ≤ 5*t^2*g t :=
      mul_le_mul (by linarith) hg.le hL.le (by positivity)
    have hdiff : (1-t)^2 ≤ (1-l)^2 := by nlinarith
    linarith only [htest, hdiff, mul_le_mul_of_nonpos_left hprod hk]
  · refine le_trans (le_trans ?_ (le_max_right _ _)) (B.right t ht ht2 hgt)
    rw [le_div_iff₀ (by positivity : 0 < 5*t^2*M)]
    have hprod : 5*l^2*m ≤ 5*t^2*M :=
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 5*l^2)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hM.le)
    linarith only [htest, hsq, mul_le_mul_of_nonpos_left hprod hk]

lemma terminal {a l L u v z : ℝ} (hl : 1/2 ≤ l) (ha : l ≤ a) (ha1 : a ≤ 1)
    (hL : 0 < L) (test : 0 < L*l + v*(1-l^2)) (hu : L < u) (hv : v ≤ z) :
    0 < u + (1/a - a)*z := by
  have ha0 : 0 < a := by linarith
  have hs : 0 ≤ 1 - a^2 := by nlinarith
  rcases le_total 0 v with hv0 | hv0
  · have hfac : 0 ≤ 1/a - a := sub_nonneg.mpr ((le_div_iff₀ ha0).mpr (by nlinarith))
    exact add_pos_of_pos_of_nonneg (hL.trans hu) (mul_nonneg hfac (hv0.trans hv))
  · have hsq : 1-a^2 ≤ 1-l^2 := by nlinarith
    have haux : 0 < a*u + (1-a^2)*z := by
      linarith only [test, mul_le_mul_of_nonneg_right ha hL.le, mul_lt_mul_of_pos_left hu ha0,
        mul_le_mul_of_nonpos_left hsq hv0, mul_le_mul_of_nonneg_left hv hs]
    have he : a * (u + (1/a-a)*z) = a*u + (1-a^2)*z := by
      field_simp
    exact pos_of_mul_pos_right (he.symm ▸ haux : 0 < a * (u + (1/a-a)*z)) ha0.le

end Curve289

namespace Curve289

-- A row records the right endpoint, lower bounds for the gap and its
-- derivative there, a lower bound for the second derivative on the
-- interval, and a strict lower bound for the gap if needed. All entries
-- are in units of 10^(-8).
def scale : Int := 100000000

structure Row where
  r : Int
  u : Int
  v : Int
  k : Int
  L : Int

def stepOK (m M l u v : Int) (z : Row) : Bool :=
  let D := scale
  let h := z.r - l
  decide (l ≤ z.r ∧ z.r ≤ D ∧
    2 * D^2 * (z.u - u) ≤ 2 * D * v * h + z.k * h^2 ∧
    D * (z.v - v) ≤ z.k * h ∧
    ((2 * z.r ≤ D ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 < z.k ∧
        5 * z.k * (M + D - 2*l) ≤ D^2) ∨
     (D ≤ 2*l ∧ z.k ≤ 0 ∧ 0 < z.L ∧ z.L < u ∧ z.L < z.u ∧
        0 < z.L * l * D + z.v * (D^2 - l^2) ∧
        ((z.k = 0 ∧ (2*z.r - D)*(D^2 + z.r^2) ≤ m*D^2) ∨
        (-(5*z.k*l^2*z.L) ≥ (D-l)^2 * D^2 ∨
         -(5*z.k*l^2*m) ≥ (D^2-l^2)*D^2)))))

def stepsOK (m M l u v : Int) : List Row → Bool
  | [] => decide (scale ≤ l)
  | z :: zs => stepOK m M l u v z && stepsOK m M z.r z.u z.v zs

end Curve289

namespace Curve289

noncomputable def val (i : ℤ) : ℝ := (i : ℝ) / 100000000

def admissible (m M l u v r U V k L : ℝ) : Prop :=
  l ≤ r ∧ r ≤ 1 ∧
  U ≤ u + v * (r-l) + k * (r-l)^2 / 2 ∧ V ≤ v + k * (r-l) ∧
  ((r ≤ 1/2 ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 < k ∧ 5*k*(M+1-2*l) ≤ 1) ∨
   (1/2 ≤ l ∧ k ≤ 0 ∧ 0 < L ∧ L < u ∧ L < U ∧ 0 < L*l + V*(1-l^2) ∧
      ((k = 0 ∧ (2*r - 1)*(1 + r^2) ≤ m) ∨
        (-(5*k*l^2*L) ≥ (1-l)^2 ∨ -(5*k*l^2*m) ≥ (1-l^2)))))

set_option maxHeartbeats 1500000 in
lemma scaledStep {m M l u v : ℤ} {z : Row} (h : stepOK m M l u v z = true) :
    admissible (val m) (val M) (val l) (val u) (val v)
      (val z.r) (val z.u) (val z.v) (val z.k) (val z.L) := by
  unfold stepOK at h
  dsimp only at h
  have H := of_decide_eq_true h
  unfold scale at H
  clear h
  unfold admissible val
  rcases H with ⟨hl, hr, hu, hv, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have f := (Int.cast_le (R := ℝ)).mpr hl
    linarith only [f]
  · have f := (Int.cast_le (R := ℝ)).mpr hr
    push_cast at f
    linarith only [f]
  · have f := (Int.cast_le (R := ℝ)).mpr hu
    push_cast at f
    linarith only [f]
  · have f := (Int.cast_le (R := ℝ)).mpr hv
    push_cast at f
    linarith only [f]
  rcases h with ⟨a, b, d, e, f⟩ | ⟨a, b, d, e, f, j, h⟩
  · left
    have A := (Int.cast_le (R := ℝ)).mpr a
    have B := (Int.cast_le (R := ℝ)).mpr b
    have C := (Int.cast_le (R := ℝ)).mpr d
    have E := (Int.cast_lt (R := ℝ)).mpr e
    have F := (Int.cast_le (R := ℝ)).mpr f
    push_cast at A B C E F
    exact ⟨by linarith only [A], by linarith only [B], by linarith only [C],
      by linarith only [E], by linarith only [F]⟩
  right
  have A := (Int.cast_le (R := ℝ)).mpr a
  have B := (Int.cast_le (R := ℝ)).mpr b
  have C := (Int.cast_lt (R := ℝ)).mpr d
  have E := (Int.cast_lt (R := ℝ)).mpr e
  have F := (Int.cast_lt (R := ℝ)).mpr f
  have J := (Int.cast_lt (R := ℝ)).mpr j
  push_cast at A B C J
  refine ⟨by linarith only [A], by linarith only [B], by linarith only [C],
    by linarith only [E], by linarith only [F], by linarith only [J], ?_⟩
  rcases h with ⟨hk, h⟩ | (h | h)
  · have G := (Int.cast_le (R := ℝ)).mpr h
    push_cast at G
    exact Or.inl ⟨by rw [hk]; norm_num, by linarith only [G]⟩
  · have G := (Int.cast_le (R := ℝ)).mpr h
    push_cast at G
    exact Or.inr (Or.inl (by linarith only [G]))
  · have G := (Int.cast_le (R := ℝ)).mpr h
    push_cast at G
    exact Or.inr (Or.inr (by linarith only [G]))

end Curve289

namespace Curve289

-- A concave parabola is bounded below by the smaller endpoint value.
lemma arch {u v k L l r : ℝ} (hk : k ≤ 0) (hu : L < u)
    (hr : L < u + v * (r - l) + k * (r - l)^2 / 2)
    (t : ℝ) (ht : t ∈ Set.Icc l r) :
    L < u + v * (t - l) + k * (t - l)^2 / 2 := by
  rcases le_total 0 (v + k * (t - l) / 2) with h | h
  · have H := mul_nonneg (sub_nonneg.mpr ht.1) h
    linarith only [hu, H]
  · have H := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h
    have I := mul_nonpos_of_nonpos_of_nonneg hk
      (mul_nonneg (sub_nonneg.mpr (ht.1.trans ht.2)) (sub_nonneg.mpr ht.2))
    linarith only [hr, H, I]

set_option maxHeartbeats 800000 in
lemma advance {g p q : ℝ → ℝ} {a M m n l u v r U V k L : ℝ}
    (B : Bounds g p q a M) (hm : m ≤ M) (hn : M ≤ n)
    (hl : 0 ≤ l) (hla : l ≤ a) (gu : u ≤ g l) (pv : v ≤ p l)
    (S : admissible m n l u v r U V k L) :
    (0 < g a + (1/a - a)*p a) ∨ (r ≤ a ∧ r < 1 ∧ U ≤ g r ∧ V ≤ p r) := by
  rcases S with ⟨hlr, hr, hU, hV, early | late⟩
  · rcases early with ⟨half, hu, hv, hk, check⟩
    have hra := half.trans B.ha
    have low : ∀ t ∈ Set.Icc l r, 0 ≤ g t → k ≤ q t := by
      intro t ht hg
      have hh := ht.2.trans half
      refine le_trans ?_ (B.left t ⟨hl.trans ht.1, ht.2.trans hra⟩ hh hg)
      have hd : 0 < M + 1 - 2*t := by linarith only [B.hm, hh]
      apply (le_div_iff₀ hd).mpr
      have he := mul_le_mul_of_nonneg_left
        (show M+1-2*t ≤ n+1-2*l by linarith only [ht.1, hn]) hk.le
      linarith only [he, check]
    have h := startBound hl hlr hra B.dg B.dp (hu.trans gu) (hv.trans pv) low hk B.cq
    refine Or.inr ⟨hra, by linarith only [half], hU.trans ?_, hV.trans ?_⟩
    · have he := mul_le_mul_of_nonneg_right pv (sub_nonneg.mpr hlr)
      linarith only [h.1, gu, he]
    · linarith only [h.2, pv]
  · rcases late with ⟨half, hk, hL, hu, hLU, hterm, test⟩
    have bar := arch (v := v) (l := l) (r := r) hk hu (lt_of_lt_of_le hLU hU)
    have step : ∀ s ∈ Set.Icc l r, s ≤ a →
        u + v * (s-l) + k * (s-l)^2 / 2 ≤ g s ∧ v + k * (s-l) ≤ p s := by
      intro s hs hsa
      apply propagate hl hs.1 hsa B.dg B.dp gu pv (L := L)
      · exact fun t ht => bar t ⟨ht.1, ht.2.trans hs.2⟩
      · intro t ht hg
        exact lateBound B hm half hr hk hL test t
          ⟨hl.trans ht.1, ht.2.trans hsa⟩ ⟨ht.1, ht.2.trans hs.2⟩ hg
    rcases le_or_gt a r with har | hra
    · have H := step a ⟨hla, har⟩ le_rfl
      have he := mul_le_mul_of_nonpos_left
        (show a-l ≤ r-l by linarith only [har]) hk
      exact Or.inl (terminal half hla B.ha1 hL hterm
        ((bar a ⟨hla, har⟩).trans_le H.1) (by linarith only [hV, he, H.2]))
    · have H := step r ⟨hlr, le_rfl⟩ hra.le
      exact Or.inr ⟨hra.le, hra.trans_le B.ha1, hU.trans H.1, hV.trans H.2⟩

lemma fromTable {g p q : ℝ → ℝ} {a M : ℝ} (B : Bounds g p q a M)
    {m n : ℤ} (hm : val m ≤ M) (hn : M ≤ val n)
    {rows : List Row} (ok : stepsOK m n 0 0 0 rows = true) :
    0 < g a + (1/a - a)*p a := by
  suffices h : ∀ (tab : List Row) (l u v : ℤ), stepsOK m n l u v tab = true →
      0 ≤ val l → val l ≤ a → val l < 1 → val u ≤ g (val l) → val v ≤ p (val l) →
      0 < g a + (1/a - a)*p a by
    have e : val 0 = 0 := by norm_num [val]
    exact h rows 0 0 0 ok (by rw [e]) (by rw [e]; linarith [B.ha])
      (by rw [e]; norm_num) (by rw [e]; exact B.g0) (by rw [e]; exact B.p0)
  intro tab
  induction tab with
  | nil =>
    intro l u v E _ _ lt _ _
    simp only [stepsOK, scale] at E
    have f := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true E)
    push_cast at f
    unfold val at lt
    linarith only [f, lt]
  | cons z zs ih =>
    intro l u v E hl hla _ hu hv
    rw [stepsOK, Bool.and_eq_true] at E
    have S := scaledStep E.1
    rcases advance B hm hn hl hla hu hv S with done | ⟨ha, h1, hU, hV⟩
    · exact done
    · exact ih z.r z.u z.v E.2 (hl.trans S.1) ha h1 hU hV

end Curve289

namespace Curve289
def table0 : List Row := [
  ⟨1657373, 2662, 321326, 19387707, 0⟩,
  ⟨3296017, 10616, 649568, 20031368, 0⟩,
  ⟨4915717, 23853, 985027, 20711198, 0⟩,
  ⟨6516247, 42363, 1328022, 21430091, 0⟩,
  ⟨8097376, 66134, 1678894, 22191239, 0⟩,
  ⟨9658862, 95153, 2038007, 22998181, 0⟩,
  ⟨11200455, 129405, 2405751, 23854841, 0⟩,
  ⟨12721896, 168873, 2782544, 24765582, 0⟩,
  ⟨14222912, 213538, 3168834, 25735270, 0⟩,
  ⟨15703224, 263379, 3565103, 26769345, 0⟩,
  ⟨17162536, 318372, 3971870, 27873904, 0⟩,
  ⟨18600543, 378491, 4389694, 29055798, 0⟩,
  ⟨20016923, 443707, 4819179, 30322757, 0⟩,
  ⟨21411342, 513986, 5260979, 31683518, 0⟩,
  ⟨22783447, 589292, 5715804, 33148000, 0⟩,
  ⟨24132871, 669584, 6184425, 34727495, 0⟩,
  ⟨25459225, 754816, 6667680, 36434912, 0⟩,
  ⟨26762100, 844936, 7166486, 38285060, 0⟩,
  ⟨28041066, 939888, 7681845, 40295001, 0⟩,
  ⟨29295667, 1039608, 8214855, 42484478, 0⟩,
  ⟨30525420, 1144023, 8766724, 44876441, 0⟩,
  ⟨31729813, 1253053, 9338782, 47497693, 0⟩,
  ⟨32908300, 1366607, 9932500, 50379709, 0⟩,
  ⟨34060299, 1484583, 10549506, 53559643, 0⟩,
  ⟨35185185, 1606864, 11191609, 57081616, 0⟩,
  ⟨36282289, 1733318, 11860824, 60998339, 0⟩,
  ⟨37350889, 1863795, 12559402, 65373214, 0⟩,
  ⟨38390203, 1998122, 13289863, 70283033, 0⟩,
  ⟨39399381, 2136101, 14055036, 75821501, 0⟩,
  ⟨40377496, 2277502, 14858106, 82103875, 0⟩,
  ⟨41323526, 2422058, 15702656, 89273136, 0⟩,
  ⟨42236344, 2569457, 16592728, 97508197, 0⟩,
  ⟨43114696, 2719328, 17532872, 107035095, 0⟩,
  ⟨43957172, 2871230, 18528191, 118142171, 0⟩,
  ⟨44762172, 3024633, 19584357, 131200847, 0⟩,
  ⟨45527864, 3178889, 20707582, 146694202, 0⟩,
  ⟨46252115, 3333198, 21904451, 165256204, 0⟩,
  ⟨46932403, 3486555, 23181517, 187724365, 0⟩,
  ⟨47565678, 3637673, 24544374, 215207833, 0⟩,
  ⟨48148148, 3784863, 25995688, 249165544, 0⟩,
  ⟨48674923, 3925845, 27531060, 291466502, 0⟩,
  ⟨49139337, 4057416, 29130198, 344334712, 0⟩,
  ⟨49531514, 4174809, 30737654, 409880245, 0⟩,
  ⟨49834365, 4270138, 32216736, 488386176, 0⟩,
  ⟨50000000, 4324286, 33166092, 573161484, 0⟩,
  ⟨51367538, 4734597, 26841171, -462504206, 4324285⟩,
  ⟨52720091, 5063004, 21719916, -378636154, 4734596⟩,
  ⟨54057571, 5325087, 17470687, -317704066, 5063003⟩,
  ⟨55379885, 5532387, 13883509, -271280278, 5325086⟩,
  ⟨56686939, 5693805, 10816123, -234679306, 5532386⟩,
  ⟨57978636, 5816408, 8167257, -205068628, 5693804⟩,
  ⟨59254878, 5905931, 5862036, -180625687, 5816407⟩,
  ⟨60515562, 5967108, 3843432, -160119686, 5905930⟩,
  ⟨61760586, 6003900, 2066946, -142686850, 5967107⟩,
  ⟨62989841, 6019659, 497167, -127701577, 6003899⟩,
  ⟨64203219, 6017244, -895123, -114744882, 6017243⟩,
  ⟨65400607, 5999096, -2136071, -103637899, 5999095⟩,
  ⟨66581888, 5967318, -3244168, -93804633, 5967317⟩,
  ⟨67746945, 5923749, -4235074, -85052098, 5923748⟩,
  ⟨68895653, 5870005, -5122156, -77224283, 5870004⟩,
  ⟨70027887, 5807510, -5916914, -70193782, 5807509⟩,
  ⟨71143517, 5737525, -6629305, -63855478, 5737524⟩,
  ⟨72242409, 5661166, -7268003, -58121969, 5661165⟩,
  ⟨73324424, 5579427, -7840606, -52919969, 5579426⟩,
  ⟨74389419, 5493192, -8353802, -48187633, 5493191⟩,
  ⟨75437247, 5403250, -8813510, -43872416, 5403249⟩,
  ⟨76467754, 5310306, -9224986, -39929416, 5310305⟩,
  ⟨77480783, 5214990, -9592919, -36320072, 5214989⟩,
  ⟨78476169, 5117868, -9921507, -33011068, 5117867⟩,
  ⟨79453743, 5019445, -10214521, -29973534, 5019444⟩,
  ⟨80413328, 4920176, -10475359, -27182298, 4920175⟩,
  ⟨81354740, 4820468, -10707091, -24615356, 4820467⟩,
  ⟨82277789, 4720688, -10912501, -22253379, 4720687⟩,
  ⟨83182275, 4621164, -11094116, -20079334, 4621163⟩,
  ⟨84067992, 4522192, -11254238, -18078151, 4522191⟩,
  ⟨84934722, 4424038, -11394965, -16236445, 4424037⟩,
  ⟨85782240, 4326941, -11518214, -14542293, 4326940⟩,
  ⟨86610306, 4231117, -11625739, -12985021, 4231116⟩,
  ⟨87418673, 4136760, -11719147, -11555053, 4136759⟩,
  ⟨88207077, 4044047, -11799910, -10243737, 4044046⟩,
  ⟨88975244, 3953137, -11869378, -9043246, 3953136⟩,
  ⟨89722881, 3864175, -11928789, -7946446, 3864174⟩,
  ⟨90449681, 3777293, -11979279, -6946816, 3777292⟩,
  ⟨91155317, 3692612, -12021888, -6038348, 3692611⟩,
  ⟨91839441, 3610245, -12057569, -5215477, 3610244⟩,
  ⟨92501682, 3530296, -12087192, -4473015, 3530295⟩,
  ⟨93141643, 3452864, -12111550, -3806091, 3452863⟩,
  ⟨93758900, 3378043, -12131365, -3210091, 3378042⟩,
  ⟨94352992, 3305924, -12147291, -2680616, 3305923⟩,
  ⟨94923423, 3236596, -12159918, -2213437, 3236595⟩,
  ⟨95469651, 3170148, -12169775, -1804454, 3170147⟩,
  ⟨95991084, 3106671, -12177335, -1449665, 3106670⟩,
  ⟨96487070, 3046259, -12183015, -1145132, 3046258⟩,
  ⟨96956885, 2989011, -12187183, -886959, 2989010⟩,
  ⟨97399718, 2935035, -12190156, -671269, 2935034⟩,
  ⟨97814652, 2884449, -12192207, -494189, 2884448⟩,
  ⟨98200636, 2837386, -12193566, -351840, 2837385⟩,
  ⟨98556449, 2793998, -12194422, -240334, 2793997⟩,
  ⟨98880639, 2754464, -12194927, -155772, 2754463⟩,
  ⟨99171446, 2718999, -12195202, -94263, 2718998⟩,
  ⟨99426651, 2687876, -12195335, -51939, 2687875⟩,
  ⟨99643327, 2661451, -12195390, -24989, 2661450⟩,
  ⟨99817308, 2640233, -12195407, -9706, 2640232⟩,
  ⟨99941787, 2625052, -12195411, -2553, 2625051⟩,
  ⟨100000000, 2617952, -12195412, -260, 2617951⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid0 : stepsOK 0 3158148 0 0 0 table0 = true := by decide +kernel
def table1 : List Row := [
  ⟨1657373, 2609, 314871, 18998232, 0⟩,
  ⟨3296017, 10402, 636305, 19615880, 0⟩,
  ⟨4915717, 23366, 964575, 20267342, 0⟩,
  ⟨6516247, 41488, 1299969, 20955240, 0⟩,
  ⟨8097376, 64752, 1642796, 21682459, 0⟩,
  ⟨9658862, 93141, 1993383, 22452182, 0⟩,
  ⟨11200455, 126635, 2352079, 23267927, 0⟩,
  ⟨12721896, 165213, 2719257, 24133591, 0⟩,
  ⟨14222912, 208851, 3095314, 25053501, 0⟩,
  ⟨15703224, 257523, 3480675, 26032470, 0⟩,
  ⟨17162536, 311199, 3875796, 27075871, 0⟩,
  ⟨18600543, 369847, 4281165, 28189707, 0⟩,
  ⟨20016923, 433431, 4697307, 29380713, 0⟩,
  ⟨21411342, 501911, 5124786, 30656458, 0⟩,
  ⟨22783447, 575243, 5564209, 32025482, 0⟩,
  ⟨24132871, 653377, 6016231, 33497437, 0⟩,
  ⟨25459225, 736259, 6481559, 35083280, 0⟩,
  ⟨26762100, 823828, 6960958, 36795479, 0⟩,
  ⟨28041066, 916017, 7455256, 38648274, 0⟩,
  ⟨29295667, 1012750, 7965351, 40657991, 0⟩,
  ⟨30525420, 1113943, 8492219, 42843415, 0⟩,
  ⟨31729813, 1219502, 9036920, 45226242, 0⟩,
  ⟨32908300, 1329322, 9600609, 47831639, 0⟩,
  ⟨34060299, 1443284, 10184544, 50688922, 0⟩,
  ⟨35185185, 1561254, 10790096, 53832388, 0⟩,
  ⟨36282289, 1683081, 11418762, 57302349, 0⟩,
  ⟨37350889, 1808593, 12072172, 61146418, 0⟩,
  ⟨38390203, 1937594, 12752102, 65421103, 0⟩,
  ⟨39399381, 2069859, 13460482, 70193794, 0⟩,
  ⟨40377496, 2205131, 14199401, 75545273, 0⟩,
  ⟨41323526, 2343111, 14971104, 81572851, 0⟩,
  ⟨42236344, 2483452, 15777982, 88394269, 0⟩,
  ⟨43114696, 2625747, 16622540, 96152621, 0⟩,
  ⟨43957172, 2769514, 17507328, 105022374, 0⟩,
  ⟨44762172, 2914181, 18434821, 115216605, 0⟩,
  ⟨45527864, 3059057, 19407214, 126995342, 0⟩,
  ⟨46252115, 3203303, 20426049, 140674428, 0⟩,
  ⟨46932403, 3345883, 21491602, 156632734, 0⟩,
  ⟨47565678, 3485499, 22601817, 175313308, 0⟩,
  ⟨48148148, 3620493, 23750492, 197207599, 0⟩,
  ⟨48674923, 3748695, 24924147, 222800091, 0⟩,
  ⟨49139337, 3867168, 26096449, 252426226, 0⟩,
  ⟨49531514, 3971711, 27217871, 285947986, 0⟩,
  ⟨49834365, 4055617, 28193248, 322065081, 0⟩,
  ⟨50000000, 4102804, 28784355, 356873736, 0⟩,
  ⟨51250590, 4462778, 28784355, 0, 4102803⟩,
  ⟨52583923, 4810526, 23378001, -405476603, 4462777⟩,
  ⟨53902647, 5089423, 18920035, -338051442, 4810525⟩,
  ⟨55206674, 5311709, 15172204, -287404342, 5089422⟩,
  ⟨56495914, 5486714, 11976452, -247878728, 5311708⟩,
  ⟨57770276, 5621786, 9221991, -216144293, 5486713⟩,
  ⟨59029666, 5722851, 6827883, -190100547, 5621785⟩,
  ⟨60273987, 5794778, 4733054, -168351113, 5722850⟩,
  ⟨61503139, 5841628, 2890208, -149928222, 5794777⟩,
  ⟨62717022, 5866829, 1261928, -134138130, 5841627⟩,
  ⟨63915532, 5873301, -181911, -120469463, 5866828⟩,
  ⟨65098561, 5863541, -1468066, -108717111, 5863540⟩,
  ⟨66266000, 5839693, -2617326, -98442797, 5839692⟩,
  ⟨67417735, 5803625, -3645905, -89306876, 5803624⟩,
  ⟨68553652, 5756975, -4567620, -81142794, 5756974⟩,
  ⟨69673629, 5701189, -5394330, -73814873, 5701188⟩,
  ⟨70777544, 5637544, -6136289, -67211588, 5637543⟩,
  ⟨71865270, 5567175, -6802417, -61240349, 5567174⟩,
  ⟨72936676, 5491089, -7400516, -55823746, 5491088⟩,
  ⟨73991628, 5410184, -7937451, -50896555, 5410183⟩,
  ⟨75029986, 5325263, -8419285, -46403442, 5325262⟩,
  ⟨76051606, 5237042, -8851402, -42297224, 5237041⟩,
  ⟨77056338, 5146163, -9238600, -38537413, 5146162⟩,
  ⟨78044029, 5053202, -9585172, -35089095, 5053201⟩,
  ⟨79014519, 4958675, -9894973, -31922021, 4958674⟩,
  ⟨79967642, 4863046, -10171473, -29009869, 4863045⟩,
  ⟨80903226, 4766730, -10417810, -26329651, 4766729⟩,
  ⟨81821092, 4670103, -10636824, -23861183, 4670102⟩,
  ⟨82721053, 4573501, -10831096, -21586705, 4573500⟩,
  ⟨83602917, 4477227, -11002976, -19490520, 4477226⟩,
  ⟨84466480, 4381554, -11154607, -17558696, 4381553⟩,
  ⟨85311532, 4286728, -11287947, -15778843, 4286727⟩,
  ⟨86137851, 4192970, -11404788, -14139885, 4192969⟩,
  ⟨86945206, 4100481, -11506773, -12631891, 4100480⟩,
  ⟨87733354, 4009441, -11595408, -11245922, 4009440⟩,
  ⟨88502039, 3920014, -11672076, -9973893, 3920013⟩,
  ⟨89250993, 3832348, -11738048, -8808466, 3832347⟩,
  ⟨89979931, 3746579, -11794490, -7742939, 3746578⟩,
  ⟨90688552, 3662830, -11842472, -6771167, 3662829⟩,
  ⟨91376538, 3581216, -11882978, -5887476, 3581215⟩,
  ⟨92043551, 3501841, -11916907, -5086601, 3501840⟩,
  ⟨92689228, 3424805, -11945082, -4363612, 3424804⟩,
  ⟨93313183, 3350200, -11968255, -3713876, 3350199⟩,
  ⟨93915001, 3278116, -11987110, -3132988, 3278115⟩,
  ⟨94494234, 3208638, -12002268, -2616740, 3208637⟩,
  ⟨95050397, 3141852, -12014288, -2161073, 3141851⟩,
  ⟨95582963, 3077842, -12023673, -1762044, 3077841⟩,
  ⟨96091354, 3016696, -12030871, -1415793, 3016695⟩,
  ⟨96574935, 2958503, -12036280, -1118516, 2958502⟩,
  ⟨97032999, 2903360, -12040249, -866440, 2903359⟩,
  ⟨97464756, 2851369, -12043081, -655803, 2851368⟩,
  ⟨97869312, 2802644, -12045035, -482844, 2802643⟩,
  ⟨98245642, 2757312, -12046329, -343789, 2757311⟩,
  ⟨98592555, 2715520, -12047144, -234849, 2715519⟩,
  ⟨98908637, 2677440, -12047626, -152225, 2677439⟩,
  ⟨99192169, 2643280, -12047888, -92121, 2643279⟩,
  ⟨99440991, 2613302, -12048015, -50761, 2613301⟩,
  ⟨99652248, 2587849, -12048067, -24423, 2587848⟩,
  ⟨99821877, 2567411, -12048084, -9487, 2567410⟩,
  ⟨99943243, 2552788, -12048088, -2495, 2552787⟩,
  ⟨100000000, 2545949, -12048089, -254, 2545948⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid1 : stepsOK 3158148 5272953 0 0 0 table1 = true := by decide +kernel
def table2 : List Row := [
  ⟨1657373, 2568, 309948, 18701182, 0⟩,
  ⟨3296017, 10238, 626195, 19299363, 0⟩,
  ⟨4915717, 22994, 948995, 19929633, 0⟩,
  ⟨6516247, 40820, 1278614, 20594422, 0⟩,
  ⟨8097376, 63698, 1615337, 21296393, 0⟩,
  ⟨9658862, 91608, 1959464, 22038481, 0⟩,
  ⟨11200455, 124527, 2311315, 22823915, 0⟩,
  ⟨12721896, 162430, 2671231, 23656265, 0⟩,
  ⟨14222912, 205290, 3039572, 24539481, 0⟩,
  ⟨15703224, 253076, 3416724, 25477939, 0⟩,
  ⟨17162536, 305755, 3803098, 26476508, 0⟩,
  ⟨18600543, 363291, 4199133, 27540608, 0⟩,
  ⟨20016923, 425643, 4605298, 28676292, 0⟩,
  ⟨21411342, 492766, 5022094, 29890334, 0⟩,
  ⟨22783447, 564610, 5450058, 31190336, 0⟩,
  ⟨24132871, 641121, 5889765, 32584851, 0⟩,
  ⟨25459225, 722238, 6341833, 34083531, 0⟩,
  ⟨26762100, 807893, 6806924, 35697292, 0⟩,
  ⟨28041066, 898013, 7285750, 37438525, 0⟩,
  ⟨29295667, 992514, 7779075, 39321332, 0⟩,
  ⟨30525420, 1091304, 8287723, 41361818, 0⟩,
  ⟨31729813, 1194281, 8812578, 43578426, 0⟩,
  ⟨32908300, 1301329, 9354591, 45992361, 0⟩,
  ⟨34060299, 1412320, 9914785, 48628070, 0⟩,
  ⟨35185185, 1527109, 10494257, 51513850, 0⟩,
  ⟨36282289, 1645532, 11094181, 54682551, 0⟩,
  ⟨37350889, 1767405, 11715811, 58172459, 0⟩,
  ⟨38390203, 1892519, 12360480, 62028332, 0⟩,
  ⟨39399381, 2020634, 13029591, 66302660, 0⟩,
  ⟨40377496, 2151477, 13724611, 71057180, 0⟩,
  ⟨41323526, 2284733, 14447043, 76364686, 0⟩,
  ⟨42236344, 2420037, 15198393, 82311111, 0⟩,
  ⟨43114696, 2556965, 15980108, 88997980, 0⟩,
  ⟨43957172, 2695019, 16793476, 96545057, 0⟩,
  ⟨44762172, 2833611, 17639474, 105092995, 0⟩,
  ⟨45527864, 2972040, 18518530, 114805527, 0⟩,
  ⟨46252115, 3109461, 19430146, 125870235, 0⟩,
  ⟨46932403, 3244846, 20372315, 138495734, 0⟩,
  ⟨47565678, 3376924, 21340603, 152901668, 0⟩,
  ⟨48148148, 3504098, 22326691, 169294225, 0⟩,
  ⟨48674923, 3624315, 23316050, 187814377, 0⟩,
  ⟨49139337, 3734845, 24284056, 208436205, 0⟩,
  ⟨49531514, 3831856, 25189104, 230775426, 0⟩,
  ⟨49834365, 3909305, 25957558, 253740129, 0⟩,
  ⟨50000000, 3952676, 26412825, 274862026, 0⟩,
  ⟨52074053, 4500491, 26412825, 0, 3952675⟩,
  ⟨53384864, 4814374, 21478713, -376416663, 4500490⟩,
  ⟨54681312, 5066215, 17372296, -316743631, 4814373⟩,
  ⟨55963312, 5266645, 13896043, -271158529, 5066214⟩,
  ⟨57230775, 5423885, 10915785, -235135668, 5266644⟩,
  ⟨58483611, 5544480, 8335799, -205931656, 5423884⟩,
  ⟨59721727, 5633754, 6085183, -181777464, 5544479⟩,
  ⟨60945029, 5696111, 4109838, -161476438, 5633753⟩,
  ⟨62153419, 5735246, 2367490, -144187527, 5696110⟩,
  ⟨63346797, 5754291, 824442, -129300820, 5735245⟩,
  ⟨64525062, 5755927, -546616, -116362434, 5754290⟩,
  ⟨65688108, 5742449, -1770997, -105273571, 5742448⟩,
  ⟨66835826, 5715835, -2866722, -95469845, 5715834⟩,
  ⟨67968107, 5677816, -3848748, -86729829, 5677815⟩,
  ⟨69084835, 5629916, -4729859, -78901093, 5629915⟩,
  ⟨70185894, 5573481, -5521070, -71859012, 5573480⟩,
  ⟨71271162, 5509705, -6231928, -65500655, 5509704⟩,
  ⟨72340515, 5439647, -6870764, -59740356, 5439646⟩,
  ⟨73393823, 5364253, -7444883, -54506189, 5364252⟩,
  ⟨74430955, 5284364, -7960726, -49737424, 5284363⟩,
  ⟨75451773, 5200734, -8423998, -45382381, 5200733⟩,
  ⟨76456136, 5114038, -8839773, -41396869, 5114037⟩,
  ⟨77443897, 5024880, -9212583, -37742893, 5024879⟩,
  ⟨78414904, 4933804, -9546490, -34387606, 4933803⟩,
  ⟨79369001, 4841296, -9845147, -31302512, 4841295⟩,
  ⟨80306024, 4747795, -10111850, -28462748, 4747794⟩,
  ⟨81225804, 4653694, -10349582, -25846565, 4653693⟩,
  ⟨82128165, 4559349, -10561049, -23434836, 4559348⟩,
  ⟨83012925, 4465078, -10748713, -21210705, 4465077⟩,
  ⟨83879892, 4371170, -10914818, -19159236, 4371169⟩,
  ⟨84728869, 4277883, -11061413, -17267178, 4277882⟩,
  ⟨85559646, 4185451, -11190373, -15522706, 4185450⟩,
  ⟨86372007, 4094085, -11303416, -13915249, 4094084⟩,
  ⟨87165725, 4003976, -11402118, -12435305, 4003975⟩,
  ⟨87940559, 3915296, -11487926, -11074311, 3915295⟩,
  ⟨88696260, 3828201, -11562170, -9824519, 3828200⟩,
  ⟨89432562, 3742833, -11626073, -8678874, 3742832⟩,
  ⟨90149187, 3659321, -11680759, -7630934, 3659320⟩,
  ⟨90845839, 3577784, -11727259, -6674774, 3577783⟩,
  ⟨91522204, 3498332, -11766522, -5804919, 3498331⟩,
  ⟨92177949, 3421065, -11799417, -5016281, 3421064⟩,
  ⟨92812720, 3346079, -11826739, -4304088, 3346078⟩,
  ⟨93426135, 3273463, -11849214, -3663843, 3273462⟩,
  ⟨94017787, 3203302, -11867504, -3091271, 3203301⟩,
  ⟨94587236, 3135680, -11882209, -2582273, 3135679⟩,
  ⟨95134004, 3070680, -11893871, -2132892, 3070679⟩,
  ⟨95657574, 3008383, -11902978, -1739278, 3008382⟩,
  ⟨96157378, 2948873, -11909964, -1397656, 2948872⟩,
  ⟨96632790, 2892239, -11915214, -1104298, 2892238⟩,
  ⟨97083117, 2838572, -11919067, -855504, 2838571⟩,
  ⟨97507581, 2787974, -11921816, -647578, 2787973⟩,
  ⟨97905303, 2740554, -11923713, -476823, 2740553⟩,
  ⟨98275276, 2696437, -11924970, -339524, 2696436⟩,
  ⟨98616329, 2655765, -11925762, -231949, 2655764⟩,
  ⟨98927072, 2618705, -11926230, -150353, 2618704⟩,
  ⟨99205815, 2585461, -11926484, -90992, 2585460⟩,
  ⟨99450434, 2556286, -11926607, -50141, 2556285⟩,
  ⟨99658122, 2531515, -11926658, -24126, 2531514⟩,
  ⟨99824886, 2511625, -11926674, -9372, 2511624⟩,
  ⟨99944202, 2497394, -11926677, -2465, 2497393⟩,
  ⟨100000000, 2490739, -11926678, -251, 2490738⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid2 : stepsOK 5272953 6945108 0 0 0 table2 = true := by decide +kernel
def table3 : List Row := [
  ⟨1657373, 2533, 305760, 18448527, 0⟩,
  ⟨3296017, 10098, 617600, 19030403, 0⟩,
  ⟨4915717, 22677, 935756, 19642949, 0⟩,
  ⟨6516247, 40252, 1260478, 20288440, 0⟩,
  ⟨8097376, 62802, 1592030, 20969363, 0⟩,
  ⟨9658862, 90305, 1930692, 21688449, 0⟩,
  ⟨11200455, 122735, 2276759, 22448701, 0⟩,
  ⟨12721896, 160065, 2630546, 23253427, 0⟩,
  ⟨14222912, 202265, 2992385, 24106276, 0⟩,
  ⟨15703224, 249302, 3362630, 25011282, 0⟩,
  ⟨17162536, 301138, 3741655, 25972917, 0⟩,
  ⟨18600543, 357734, 4129861, 26996140, 0⟩,
  ⟨20016923, 419045, 4527672, 28086475, 0⟩,
  ⟨21411342, 485023, 4935540, 29250076, 0⟩,
  ⟨22783447, 555614, 5353947, 30493824, 0⟩,
  ⟨24132871, 630759, 5783406, 31825423, 0⟩,
  ⟨25459225, 710392, 6224465, 33253528, 0⟩,
  ⟨26762100, 794441, 6677707, 34787881, 0⟩,
  ⟨28041066, 882826, 7143755, 36439473, 0⟩,
  ⟨29295667, 975459, 7623272, 38220745, 0⟩,
  ⟨30525420, 1072242, 8116966, 40145808, 0⟩,
  ⟨31729813, 1173065, 8625589, 42230715, 0⟩,
  ⟨32908300, 1277806, 9149942, 44493774, 0⟩,
  ⟨34060299, 1386329, 9690873, 46955923, 0⟩,
  ⟨35185185, 1498480, 10249279, 49641172, 0⟩,
  ⟨36282289, 1614089, 10826104, 52577113, 0⟩,
  ⟨37350889, 1732962, 11422335, 55795543, 0⟩,
  ⟨38390203, 1854880, 12038992, 59333171, 0⟩,
  ⟨39399381, 1979594, 12677119, 63232451, 0⟩,
  ⟨40377496, 2106821, 13337762, 67542528, 0⟩,
  ⟨41323526, 2236236, 14021933, 72320324, 0⟩,
  ⟨42236344, 2367465, 14730568, 77631665, 0⟩,
  ⟨43114696, 2500074, 15464453, 83552495, 0⟩,
  ⟨43957172, 2633558, 16224113, 90169931, 0⟩,
  ⟨44762172, 2767323, 17009655, 97582915, 0⟩,
  ⟨45527864, 2900669, 17820537, 105901964, 0⟩,
  ⟨46252115, 3032757, 18655215, 115247158, 0⟩,
  ⟨46932403, 3162575, 19510627, 125742628, 0⟩,
  ⟨47565678, 3288888, 20381411, 137504968, 0⟩,
  ⟨48148148, 3410158, 21258731, 150620794, 0⟩,
  ⟨48674923, 3524434, 22128467, 165105879, 0⟩,
  ⟨49139337, 3629151, 22968283, 180833641, 0⟩,
  ⟨49531514, 3720745, 23742490, 197412689, 0⟩,
  ⟨49834365, 3793630, 24390527, 213979105, 0⟩,
  ⟨50000000, 3834343, 24769510, 228806641, 0⟩,
  ⟨52717365, 4507420, 24769510, 0, 3834342⟩,
  ⟨54010581, 4797895, 20153475, -356942301, 4507419⟩,
  ⟨55289627, 5030945, 16287814, -302229947, 4797894⟩,
  ⟨56554418, 5216158, 12999838, -259961946, 5030944⟩,
  ⟨57804868, 5361023, 10170376, -226275486, 5216157⟩,
  ⟨59040887, 5471546, 7713385, -198782560, 5361022⟩,
  ⟨60262384, 5552640, 5564526, -175920058, 5471545⟩,
  ⟨61469265, 5608391, 3674333, -156617958, 5552639⟩,
  ⟨62661435, 5642238, 2003902, -140116841, 5608390⟩,
  ⟨63838795, 5657107, 522057, -125861599, 5642237⟩,
  ⟨65001243, 5655509, -796954, -113468367, 5655508⟩,
  ⟨66148678, 5639596, -1976656, -102812045, 5639595⟩,
  ⟨67280990, 5611230, -3033588, -93342824, 5611229⟩,
  ⟨68398072, 5572046, -3981824, -84884999, 5572045⟩,
  ⟨69499811, 5523485, -4833423, -77295878, 5523484⟩,
  ⟨70586090, 5466823, -5598798, -70458417, 5466822⟩,
  ⟨71656791, 5403192, -6286999, -64275719, 5403191⟩,
  ⟨72711789, 5333599, -6905934, -58666888, 5333598⟩,
  ⟨73750959, 5258942, -7462554, -53563897, 5258941⟩,
  ⟨74774170, 5180024, -7962998, -48909120, 5180023⟩,
  ⟨75781285, 5097562, -8412710, -44653479, 5097561⟩,
  ⟨76772166, 5012201, -8816543, -40754904, 5012200⟩,
  ⟨77746668, 4924518, -9178836, -37177159, 4924517⟩,
  ⟨78704642, 4835032, -9503483, -33888884, 4835031⟩,
  ⟨79645931, 4744209, -9793992, -30862811, 4744208⟩,
  ⟨80570377, 4652469, -10053532, -28075138, 4652468⟩,
  ⟨81477811, 4560189, -10284973, -25504993, 4560188⟩,
  ⟨82368060, 4467710, -10490924, -23134017, 4467709⟩,
  ⟨83240943, 4375338, -10673759, -20945996, 4375337⟩,
  ⟨84096273, 4283349, -10835644, -18926566, 4283348⟩,
  ⟨84933854, 4191993, -10978560, -17062941, 4191992⟩,
  ⟨85753480, 4101494, -11104322, -15343722, 4101493⟩,
  ⟨86554936, 4012055, -11214592, -13758697, 4012054⟩,
  ⟨87338000, 3923860, -11310899, -12298685, 3923859⟩,
  ⟨88102434, 3837075, -11394646, -10955393, 3837074⟩,
  ⟨88847991, 3751851, -11467124, -9721314, 3751850⟩,
  ⟨89574410, 3668325, -11529521, -8589608, 3668324⟩,
  ⟨90281415, 3586621, -11582929, -7554018, 3586620⟩,
  ⟨90968715, 3506855, -11628352, -6608786, 3506854⟩,
  ⟨91636002, 3429132, -11666712, -5748585, 3429131⟩,
  ⟨92282945, 3353551, -11698856, -4968449, 3353550⟩,
  ⟨92909195, 3280203, -11725558, -4263731, 3280202⟩,
  ⟨93514376, 3209175, -11747527, -3630032, 3209174⟩,
  ⟨94098087, 3140551, -11765408, -3063170, 3140550⟩,
  ⟨94659892, 3074411, -11779786, -2559130, 3074410⟩,
  ⟨95199321, 3010836, -11791190, -2114030, 3010835⟩,
  ⟨95715863, 2949906, -11800096, -1724089, 2949905⟩,
  ⟨96208958, 2891703, -11806929, -1385592, 2891702⟩,
  ⟨96677988, 2836312, -11812065, -1094870, 2836311⟩,
  ⟨97122270, 2783824, -11815834, -848273, 2783823⟩,
  ⟨97541036, 2734337, -11818524, -642157, 2734336⟩,
  ⟨97933420, 2687959, -11820380, -472865, 2687958⟩,
  ⟨98298427, 2644811, -11821610, -336728, 2644810⟩,
  ⟨98634902, 2605032, -11822385, -230052, 2605031⟩,
  ⟨98941474, 2568787, -11822843, -149132, 2568786⟩,
  ⟨99216475, 2536273, -11823092, -90257, 2536272⟩,
  ⟨99457811, 2507739, -11823213, -49738, 2507738⟩,
  ⟨99662711, 2483513, -11823263, -23933, 2483512⟩,
  ⟨99827237, 2464060, -11823279, -9297, 2464059⟩,
  ⟨99944951, 2450142, -11823282, -2445, 2450141⟩,
  ⟨100000000, 2443633, -11823283, -249, 2443632⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid3 : stepsOK 6945108 8409735 0 0 0 table3 = true := by decide +kernel
def table4 : List Row := [
  ⟨1657373, 2501, 301903, 18215783, 0⟩,
  ⟨3296017, 9969, 609686, 18782844, 0⟩,
  ⟨4915717, 22386, 923572, 19379308, 0⟩,
  ⟨6516247, 39730, 1243795, 20007311, 0⟩,
  ⟨8097376, 61979, 1570601, 20669186, 0⟩,
  ⟨9658862, 89108, 1904251, 21367489, 0⟩,
  ⟨11200455, 121090, 2245020, 22105024, 0⟩,
  ⟨12721896, 157895, 2593199, 22884871, 0⟩,
  ⟨14222912, 199490, 2949096, 23710420, 0⟩,
  ⟨15703224, 245839, 3313036, 24585408, 0⟩,
  ⟨17162536, 296903, 3685364, 25513965, 0⟩,
  ⟨18600543, 352638, 4066445, 26500660, 0⟩,
  ⟨20016923, 412997, 4456665, 27550560, 0⟩,
  ⟨21411342, 477928, 4856435, 28669295, 0⟩,
  ⟨22783447, 547374, 5266188, 29863134, 0⟩,
  ⟨24132871, 621272, 5686386, 31139069, 0⟩,
  ⟨25459225, 699552, 6117516, 32504919, 0⟩,
  ⟨26762100, 782138, 6560095, 33969445, 0⟩,
  ⟨28041066, 868946, 7014671, 35542482, 0⟩,
  ⟨29295667, 959882, 7481822, 37235101, 0⟩,
  ⟨30525420, 1054843, 7962160, 39059787, 0⟩,
  ⟨31729813, 1153714, 8456330, 41030648, 0⟩,
  ⟨32908300, 1256368, 8965008, 43163669, 0⟩,
  ⟨34060299, 1362662, 9488902, 45476984, 0⟩,
  ⟨35185185, 1472437, 10028748, 47991217, 0⟩,
  ⟨36282289, 1585515, 10585307, 50729850, 0⟩,
  ⟨37350889, 1701696, 11159355, 53719667, 0⟩,
  ⟨38390203, 1820754, 11751672, 56991240, 0⟩,
  ⟨39399381, 1942434, 12363026, 60579471, 0⟩,
  ⟨40377496, 2066445, 12994146, 64524188, 0⟩,
  ⟨41323526, 2192455, 13645684, 68870765, 0⟩,
  ⟨42236344, 2320084, 14318163, 73670691, 0⟩,
  ⟨43114696, 2448894, 15011903, 78982072, 0⟩,
  ⟨43957172, 2578377, 15726911, 84869838, 0⟩,
  ⟨44762172, 2707940, 16462724, 91405397, 0⟩,
  ⟨45527864, 2836886, 17218196, 98665324, 0⟩,
  ⟨46252115, 2964388, 17991177, 106728358, 0⟩,
  ⟨46932403, 3089456, 18778061, 115669384, 0⟩,
  ⟨47565678, 3210890, 19573128, 125548616, 0⟩,
  ⟨48148148, 3327211, 20367574, 136392768, 0⟩,
  ⟨48674923, 3436557, 21148062, 148163579, 0⟩,
  ⟨49139337, 3536504, 21894405, 160706543, 0⟩,
  ⟨49531514, 3623704, 22575491, 173668156, 0⟩,
  ⟨49834365, 3692928, 23139887, 186360950, 0⟩,
  ⟨50000000, 3731526, 23467029, 197508236, 0⟩,
  ⟨53275264, 4500133, 23467029, 0, 3731525⟩,
  ⟨54553221, 4772115, 19098215, -341859171, 4500132⟩,
  ⟨55817175, 4990274, 15421873, -290860407, 4772114⟩,
  ⟨57067043, 5163412, 12283235, -251117482, 4990273⟩,
  ⟨58302738, 5298457, 9574194, -219232110, 5163411⟩,
  ⟨59524173, 5400997, 7215952, -193071353, 5298456⟩,
  ⟨60731257, 5475625, 5149152, -171222511, 5400996⟩,
  ⟨61923898, 5526175, 3327876, -152709424, 5475624⟩,
  ⟨63102001, 5555885, 1715831, -136833940, 5526174⟩,
  ⟨64265469, 5567517, 283805, -123082468, 5555884⟩,
  ⟨65414202, 5563443, -993006, -111149431, 5563442⟩,
  ⟨66548097, 5545702, -2136142, -100814976, 5545701⟩,
  ⟨67667050, 5516064, -3161282, -91615964, 5516063⟩,
  ⟨68770951, 5476085, -4081788, -83386563, 5476084⟩,
  ⟨69859690, 5427141, -4909140, -75991748, 5427140⟩,
  ⟨70933152, 5370449, -5653270, -69320487, 5370448⟩,
  ⟨71991219, 5307091, -6322822, -63280647, 5307090⟩,
  ⟨73033769, 5238031, -6925366, -57795148, 5238030⟩,
  ⟨74060678, 5164129, -7467565, -52799046, 5164128⟩,
  ⟨75071815, 5086155, -7955310, -48237231, 5086154⟩,
  ⟨76067048, 5004798, -8393837, -44062691, 5004797⟩,
  ⟨77046237, 4920677, -8787815, -40235059, 4920676⟩,
  ⟨78009241, 4834347, -9141426, -36719537, 4834346⟩,
  ⟨78955911, 4746307, -9458428, -33485948, 4746306⟩,
  ⟨79886094, 4657006, -9742209, -30508037, 4657005⟩,
  ⟨80799631, 4566848, -9995833, -27762847, 4566847⟩,
  ⟨81696358, 4476198, -10222080, -25230230, 4476197⟩,
  ⟨82576103, 4385383, -10423476, -22892447, 4385382⟩,
  ⟨83438687, 4294700, -10602323, -20733809, 4294699⟩,
  ⟨84283925, 4204415, -10760725, -18740412, 4204414⟩,
  ⟨85111623, 4114769, -10900605, -16899869, 4114768⟩,
  ⟨85921578, 4025980, -11023728, -15201116, 4025979⟩,
  ⟨86713578, 3938244, -11131712, -13634241, 3938243⟩,
  ⟨87487402, 3851739, -11226044, -12190321, 3851738⟩,
  ⟨88242816, 3766625, -11308092, -10861297, 3766624⟩,
  ⟨88979576, 3683049, -11379115, -9639856, 3683048⟩,
  ⟨89697424, 3601144, -11440271, -8519333, 3601143⟩,
  ⟨90396087, 3521032, -11492627, -7493624, 3521031⟩,
  ⟨91075278, 3442823, -11537163, -6557112, 3442822⟩,
  ⟨91734690, 3366621, -11574780, -5704588, 3366620⟩,
  ⟨92374000, 3292521, -11606306, -4931201, 3292520⟩,
  ⟨92992861, 3220613, -11632499, -4232391, 3220612⟩,
  ⟨93590902, 3150981, -11654052, -3603850, 3150980⟩,
  ⟨94167725, 3083707, -11671596, -3041471, 3083706⟩,
  ⟨94722901, 3018869, -11685705, -2541311, 3018868⟩,
  ⟨95255965, 2956546, -11696897, -2099549, 2956545⟩,
  ⟨95766412, 2896817, -11705639, -1712461, 2896816⟩,
  ⟨96253689, 2839761, -11712346, -1376383, 2839760⟩,
  ⟨96717185, 2785463, -11717388, -1087692, 2785462⟩,
  ⟨97156225, 2734010, -11721089, -842783, 2734009⟩,
  ⟨97570050, 2685499, -11723730, -638050, 2685498⟩,
  ⟨97957804, 2640036, -11725552, -469875, 2640035⟩,
  ⟨98318504, 2597739, -11726759, -334620, 2597738⟩,
  ⟨98651009, 2558745, -11727520, -228626, 2558744⟩,
  ⟨98953963, 2523215, -11727970, -148215, 2523214⟩,
  ⟨99225720, 2491343, -11728214, -89707, 2491342⟩,
  ⟨99464208, 2463372, -11728332, -49437, 2463371⟩,
  ⟨99666691, 2439624, -11728381, -23789, 2439623⟩,
  ⟨99829275, 2420555, -11728397, -9241, 2420554⟩,
  ⟨99945600, 2406911, -11728400, -2431, 2406910⟩,
  ⟨100000000, 2400530, -11728401, -247, 2400529⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid4 : stepsOK 8409735 9794890 0 0 0 table4 = true := by decide +kernel
def table5 : List Row := [
  ⟨1657373, 2470, 298108, 17986836, 0⟩,
  ⟨3296017, 9844, 601904, 18539515, 0⟩,
  ⟨4915717, 22101, 911596, 19120386, 0⟩,
  ⟨6516247, 39218, 1227403, 19731455, 0⟩,
  ⟨8097376, 61171, 1549556, 20374911, 0⟩,
  ⟨9658862, 87933, 1878297, 21053146, 0⟩,
  ⟨11200455, 119475, 2213882, 21768777, 0⟩,
  ⟨12721896, 155764, 2556581, 22524673, 0⟩,
  ⟨14222912, 196766, 2906677, 23323985, 0⟩,
  ⟨15703224, 242442, 3264471, 24170175, 0⟩,
  ⟨17162536, 292749, 3630277, 25067060, 0⟩,
  ⟨18600543, 347642, 4004429, 26018846, 0⟩,
  ⟨20016923, 407071, 4387279, 27030189, 0⟩,
  ⟨21411342, 470980, 4779197, 28106237, 0⟩,
  ⟨22783447, 539309, 5180574, 29252705, 0⟩,
  ⟨24132871, 611991, 5591823, 30475942, 0⟩,
  ⟨25459225, 688954, 6013378, 31783017, 0⟩,
  ⟨26762100, 770117, 6445695, 33181814, 0⟩,
  ⟨28041066, 855391, 6889255, 34681141, 0⟩,
  ⟨29295667, 944679, 7344560, 36290858, 0⟩,
  ⟨30525420, 1037873, 7812136, 38022022, 0⟩,
  ⟨31729813, 1134854, 8292532, 39887048, 0⟩,
  ⟨32908300, 1235490, 8786316, 41899906, 0⟩,
  ⟨34060299, 1339632, 9294074, 44076329, 0⟩,
  ⟨35185185, 1447117, 9816404, 46434060, 0⟩,
  ⟨36282289, 1557761, 10353909, 48993119, 0⟩,
  ⟨37350889, 1671359, 10907188, 51776113, 0⟩,
  ⟨38390203, 1787679, 11476821, 54808559, 0⟩,
  ⟨39399381, 1906460, 12063347, 58119221, 0⟩,
  ⟨40377496, 2027406, 12667239, 61740463, 0⟩,
  ⟨41323526, 2150182, 13288861, 65708554, 0⟩,
  ⟨42236344, 2274404, 13928416, 70063884, 0⟩,
  ⟨43114696, 2399631, 14585871, 74851024, 0⟩,
  ⟨43957172, 2525356, 15260849, 80118456, 0⟩,
  ⟨44762172, 2650989, 15952486, 85917720, 0⟩,
  ⟨45527864, 2775841, 16659232, 92301650, 0⟩,
  ⟨46252115, 2899100, 17378566, 99321135, 0⟩,
  ⟨46932403, 3019800, 18106606, 107019408, 0⟩,
  ⟨47565678, 3136779, 18837548, 115422640, 0⟩,
  ⟨48148148, 3248614, 19562866, 124524681, 0⟩,
  ⟨48674923, 3353529, 20270130, 134263033, 0⟩,
  ⟨49139337, 3449224, 20941123, 144481705, 0⟩,
  ⟨49531514, 3532541, 21548501, 154873621, 0⟩,
  ⟨49834365, 3598557, 22047867, 164888604, 0⟩,
  ⟨50000000, 3635314, 22335335, 173555383, 0⟩,
  ⟨53798164, 4483646, 22335335, 0, 3635313⟩,
  ⟨55061819, 4739620, 18178039, -328989727, 4483645⟩,
  ⟨56311628, 4944858, 14665185, -281071256, 4739619⟩,
  ⟨57547509, 5107509, 11656418, -243451142, 4944857⟩,
  ⟨58769375, 5234027, 9052676, -213095481, 5107508⟩,
  ⟨59977141, 5329644, 6781166, -188075322, 5234026⟩,
  ⟨61170717, 5398679, 4786699, -167100048, 5329643⟩,
  ⟨62350011, 5444748, 3026360, -149270564, 5398678⟩,
  ⟨63514930, 5470914, 1466072, -133939580, 5444747⟩,
  ⟨64665377, 5479797, 78308, -120628217, 5470913⟩,
  ⟨65801254, 5473648, -1160894, -109096422, 5473647⟩,
  ⟨66922460, 5454406, -2271398, -99045475, 5454405⟩,
  ⟨68028890, 5423760, -3268125, -90084947, 5423759⟩,
  ⟨69120438, 5383198, -4163823, -82057520, 5383197⟩,
  ⟨70196992, 5334035, -4969460, -74834786, 5334034⟩,
  ⟨71258441, 5277438, -5694546, -68310920, 5277437⟩,
  ⟨72304667, 5214445, -6347370, -62397904, 5214444⟩,
  ⟨73335550, 5145981, -6935201, -57021998, 5145980⟩,
  ⟨74350967, 5072872, -7464446, -52120951, 5072871⟩,
  ⟨75350788, 4995859, -7940780, -47641855, 4995858⟩,
  ⟨76334883, 4915605, -8369251, -43539516, 4915604⟩,
  ⟨77303114, 4832706, -8754366, -39775069, 4832705⟩,
  ⟨78255341, 4747698, -9100167, -36314961, 4747697⟩,
  ⟨79191417, 4661062, -9410290, -33130077, 4661061⟩,
  ⟨80111190, 4573231, -9688016, -30195049, 4573230⟩,
  ⟨81014504, 4484596, -9936317, -27487675, 4484595⟩,
  ⟨81901196, 4395509, -10157888, -24988447, 4395508⟩,
  ⟨82771095, 4306287, -10355183, -22680175, 4306286⟩,
  ⟨83624026, 4217217, -10530441, -20547648, 4217216⟩,
  ⟨84459805, 4128556, -10685707, -18577363, 4128555⟩,
  ⟨85278240, 4040539, -10822855, -16757283, 4040538⟩,
  ⟨86079130, 3953376, -10943603, -15076655, 3953375⟩,
  ⟨86862267, 3867257, -11049529, -13525836, 3867256⟩,
  ⟨87627431, 3782355, -11142085, -12096128, 3782354⟩,
  ⟨88374391, 3698827, -11222605, -10779676, 3698826⟩,
  ⟨89102906, 3616814, -11292320, -9569352, 3616813⟩,
  ⟨89812721, 3536446, -11352361, -8458644, 3536445⟩,
  ⟨90503565, 3457841, -11403771, -7441591, 3457840⟩,
  ⟨91175155, 3381107, -11447510, -6512700, 3381106⟩,
  ⟨91827188, 3306344, -11484460, -5666870, 3306343⟩,
  ⟨92459343, 3233646, -11515432, -4899346, 3233645⟩,
  ⟨93071278, 3163100, -11541168, -4205659, 3163099⟩,
  ⟨93662626, 3094788, -11562348, -3581576, 3094787⟩,
  ⟨94232994, 3028790, -11579591, -3023062, 3028789⟩,
  ⟨94781957, 2965184, -11593460, -2526233, 2965183⟩,
  ⟨95309056, 2904045, -11604463, -2087329, 2904044⟩,
  ⟨95813791, 2845451, -11613057, -1702673, 2845450⟩,
  ⟨96295614, 2789480, -11619652, -1368651, 2789479⟩,
  ⟨96753924, 2736214, -11624610, -1081682, 2736213⟩,
  ⟨97188050, 2685740, -11628249, -838198, 2685739⟩,
  ⟨97597244, 2638152, -11630846, -634629, 2638151⟩,
  ⟨97980658, 2593554, -11632639, -467390, 2593553⟩,
  ⟨98337322, 2552062, -11633827, -332873, 2552061⟩,
  ⟨98666106, 2513810, -11634575, -227446, 2513809⟩,
  ⟨98965670, 2478956, -11635017, -147458, 2478955⟩,
  ⟨99234385, 2447690, -11635257, -89254, 2447689⟩,
  ⟨99470204, 2420251, -11635373, -49189, 2420250⟩,
  ⟨99670421, 2396954, -11635421, -23671, 2396953⟩,
  ⟨99831186, 2378248, -11635436, -9196, 2378247⟩,
  ⟨99946209, 2364864, -11635439, -2419, 2364863⟩,
  ⟨100000000, 2358605, -11635440, -246, 2358604⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid5 : stepsOK 9794890 11192429 0 0 0 table5 = true := by decide +kernel
def table6 : List Row := [
  ⟨1657373, 2437, 294150, 17748019, 0⟩,
  ⟨3296017, 9712, 593790, 18285901, 0⟩,
  ⟨4915717, 21802, 899115, 18850746, 0⟩,
  ⟨6516247, 38683, 1210328, 19444434, 0⟩,
  ⟨8097376, 60328, 1527644, 20069010, 0⟩,
  ⟨9658862, 86708, 1851288, 20726703, 0⟩,
  ⟨11200455, 117792, 2181496, 21419948, 0⟩,
  ⟨12721896, 153545, 2518516, 22151406, 0⟩,
  ⟨14222912, 193930, 2862608, 22923992, 0⟩,
  ⟨15703224, 238906, 3214047, 23740899, 0⟩,
  ⟨17162536, 288428, 3573120, 24605638, 0⟩,
  ⟨18600543, 342448, 3940129, 25522067, 0⟩,
  ⟨20016923, 400912, 4315390, 26494437, 0⟩,
  ⟨21411342, 463762, 4699237, 27527437, 0⟩,
  ⟨22783447, 530935, 5092019, 28626249, 0⟩,
  ⟨24132871, 602360, 5494101, 29796607, 0⟩,
  ⟨25459225, 677961, 5905865, 31044867, 0⟩,
  ⟨26762100, 757655, 6327710, 32378083, 0⟩,
  ⟨28041066, 841349, 6760052, 33804095, 0⟩,
  ⟨29295667, 928941, 7203323, 35331633, 0⟩,
  ⟨30525420, 1020319, 7657967, 36970425, 0⟩,
  ⟨31729813, 1115360, 8124444, 38731325, 0⟩,
  ⟨32908300, 1213926, 8603221, 40626457, 0⟩,
  ⟨34060299, 1315866, 9094771, 42669371, 0⟩,
  ⟨35185185, 1421010, 9599566, 44875215, 0⟩,
  ⟨36282289, 1529171, 10118067, 47260923, 0⟩,
  ⟨37350889, 1640138, 10650715, 49845415, 0⟩,
  ⟨38390203, 1753675, 11197911, 52649797, 0⟩,
  ⟨39399381, 1869518, 11759998, 55697548, 0⟩,
  ⟨40377496, 1987367, 12337229, 59014690, 0⟩,
  ⟨41323526, 2106883, 12929726, 62629884, 0⟩,
  ⟨42236344, 2227681, 13537429, 66574401, 0⟩,
  ⟨43114696, 2349321, 14160021, 70881917, 0⟩,
  ⟨43957172, 2471298, 14796831, 75587969, 0⟩,
  ⟨44762172, 2593028, 15446698, 80728868, 0⟩,
  ⟨45527864, 2713833, 16107795, 86339811, 0⟩,
  ⟨46252115, 2832918, 16777377, 92451770, 0⟩,
  ⟨46932403, 2949345, 17451450, 99086428, 0⟩,
  ⟨47565678, 3061991, 18124294, 106248342, 0⟩,
  ⟨48148148, 3169491, 18787802, 113912906, 0⟩,
  ⟨48674923, 3270153, 19430511, 122008258, 0⟩,
  ⟨49139337, 3361797, 20036053, 130388440, 0⟩,
  ⟨49531514, 3441441, 20580366, 138792938, 0⟩,
  ⟨49834365, 3504441, 21024898, 146782516, 0⟩,
  ⟨50000000, 3539476, 21279331, 153611022, 0⟩,
  ⟨54321138, 4458985, 21279331, 0, 3539475⟩,
  ⟨55570489, 4700085, 17316811, -317166212, 4458984⟩,
  ⟨56806151, 4893296, 13955732, -272006327, 4700084⟩,
  ⟨58028042, 5046179, 11068284, -236309772, 4893295⟩,
  ⟨59236078, 5164757, 8563386, -207352873, 5046178⟩,
  ⟨60430173, 5253938, 6373616, -183383188, 5164756⟩,
  ⟨61610238, 5317786, 4447547, -163217140, 5253937⟩,
  ⟨62776184, 5359716, 2744985, -146024016, 5317785⟩,
  ⟨63927916, 5382628, 1233890, -131201941, 5359715⟩,
  ⟨65065341, 5389009, -111723, -118303362, 5382627⟩,
  ⟨66188361, 5380997, -1315008, -107147224, 5380996⟩,
  ⟨67296876, 5360437, -2394305, -97364150, 5360436⟩,
  ⟨68390782, 5328942, -3363828, -88629390, 5328941⟩,
  ⟨69469974, 5287935, -4235745, -80793484, 5287934⟩,
  ⟨70534343, 5238674, -5020549, -73734168, 5238673⟩,
  ⟨71583776, 5182278, -5727347, -67350432, 5182277⟩,
  ⟨72618160, 5119742, -6364095, -61558147, 5119741⟩,
  ⟨73637374, 5051954, -6937777, -56286659, 5051953⟩,
  ⟨74641297, 4979710, -7454559, -51476236, 4979709⟩,
  ⟨75629801, 4903721, -7919908, -47076054, 4903720⟩,
  ⟨76602756, 4824626, -8338694, -43042617, 4824625⟩,
  ⟨77560028, 4742999, -8715271, -39338489, 4742998⟩,
  ⟨78501476, 4659356, -9053546, -35931298, 4659355⟩,
  ⟨79426956, 4574162, -9357038, -32792928, 4574161⟩,
  ⟨80336318, 4487836, -9628927, -29898844, 4487835⟩,
  ⟨81229407, 4400755, -9872094, -27227562, 4400754⟩,
  ⟨82106062, 4313259, -10089156, -24760191, 4313258⟩,
  ⟨82966115, 4225655, -10282497, -22480061, 4225654⟩,
  ⟨83809391, 4138220, -10454293, -20372412, 4138219⟩,
  ⟨84635710, 4051205, -10606536, -18424126, 4051204⟩,
  ⟨85444880, 3964835, -10741049, -16623509, 3964834⟩,
  ⟨86236705, 3879315, -10859507, -14960102, 3879314⟩,
  ⟨87010978, 3794830, -10963450, -13424507, 3794829⟩,
  ⟨87767480, 3711547, -11054293, -12008257, 3711546⟩,
  ⟨88505986, 3629618, -11133341, -10703697, 3629617⟩,
  ⟨89226254, 3549181, -11201795, -9503863, 3549180⟩,
  ⟨89928034, 3470362, -11260762, -8402403, 3470361⟩,
  ⟨90611058, 3393275, -11311262, -7393488, 3393274⟩,
  ⟨91275046, 3318026, -11354234, -6471743, 3318025⟩,
  ⟨91919699, 3244713, -11390542, -5632174, 3244712⟩,
  ⟨92544699, 3173426, -11420981, -4870120, 3173425⟩,
  ⟨93149707, 3104251, -11446278, -4181197, 3104250⟩,
  ⟨93734361, 3037269, -11467099, -3561248, 3037268⟩,
  ⟨94298273, 2972556, -11484052, -3006307, 2972555⟩,
  ⟨94841022, 2910189, -11497689, -2512548, 2910188⟩,
  ⟨95362154, 2850242, -11508510, -2076268, 2850241⟩,
  ⟨95861176, 2792790, -11516963, -1693841, 2792789⟩,
  ⟨96337545, 2737911, -11523450, -1361694, 2737910⟩,
  ⟨96790667, 2685684, -11528327, -1076289, 2685683⟩,
  ⟨97219879, 2636195, -11531908, -834095, 2636194⟩,
  ⟨97624442, 2589535, -11534464, -631577, 2589534⟩,
  ⟨98003516, 2545807, -11536228, -465178, 2545806⟩,
  ⟨98356142, 2505125, -11537397, -331322, 2505124⟩,
  ⟨98681204, 2467620, -11538133, -226401, 2467619⟩,
  ⟨98977378, 2433446, -11538568, -146790, 2433445⟩,
  ⟨99243052, 2402790, -11538805, -88854, 2402789⟩,
  ⟨99476201, 2375887, -11538920, -48971, 2375886⟩,
  ⟨99674151, 2353045, -11538967, -23567, 2353044⟩,
  ⟨99833097, 2334704, -11538982, -9156, 2334703⟩,
  ⟨99946818, 2321581, -11538985, -2408, 2321580⟩,
  ⟨100000000, 2315444, -11538986, -245, 2315443⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid6 : stepsOK 11192429 12688629 0 0 0 table6 = true := by decide +kernel
def table7 : List Row := [
  ⟨1657373, 2401, 289784, 17484574, 0⟩,
  ⟨3296017, 9567, 584844, 18006371, 0⟩,
  ⟨4915717, 21473, 885360, 18553821, 0⟩,
  ⟨6516247, 38093, 1191520, 19128668, 0⟩,
  ⟨8097376, 59399, 1503521, 19732808, 0⟩,
  ⟨9658862, 85359, 1821569, 20368301, 0⟩,
  ⟨11200455, 115939, 2145879, 21037392, 0⟩,
  ⟨12721896, 151103, 2476678, 21742526, 0⟩,
  ⟨14222912, 190811, 2814202, 22486374, 0⟩,
  ⟨15703224, 235019, 3158698, 23271856, 0⟩,
  ⟨17162536, 283680, 3510423, 24102166, 0⟩,
  ⟨18600543, 336742, 3869648, 24980805, 0⟩,
  ⟨20016923, 394150, 4236654, 25911617, 0⟩,
  ⟨21411342, 455841, 4611736, 26898823, 0⟩,
  ⟨22783447, 521749, 4995199, 27947068, 0⟩,
  ⟨24132871, 591801, 5387361, 29061468, 0⟩,
  ⟨25459225, 665917, 5788552, 30247668, 0⟩,
  ⟨26762100, 744009, 6199112, 31511897, 0⟩,
  ⟨28041066, 825981, 6619393, 32861042, 0⟩,
  ⟨29295667, 911727, 7049755, 34302723, 0⟩,
  ⟨30525420, 1001132, 7490564, 35845372, 0⟩,
  ⟨31729813, 1094067, 7942191, 37498335, 0⟩,
  ⟨32908300, 1190391, 8405005, 39271964, 0⟩,
  ⟨34060299, 1289948, 8879372, 41177731, 0⟩,
  ⟨35185185, 1392565, 9365641, 43228341, 0⟩,
  ⟨36282289, 1498050, 9864141, 45437846, 0⟩,
  ⟨37350889, 1606188, 10375164, 47821762, 0⟩,
  ⟨38390203, 1716740, 10898948, 50397176, 0⟩,
  ⟨39399381, 1829437, 11435657, 53182811, 0⟩,
  ⟨40377496, 1943979, 11985348, 56199067, 0⟩,
  ⟨41323526, 2060025, 12547932, 59467971, 0⟩,
  ⟨42236344, 2177190, 13123125, 63012986, 0⟩,
  ⟨43114696, 2295036, 13710379, 66858655, 0⟩,
  ⟨43957172, 2413063, 14308789, 71029918, 0⟩,
  ⟨44762172, 2530696, 14916974, 75550963, 0⟩,
  ⟨45527864, 2647272, 15532922, 80443413, 0⟩,
  ⟨46252115, 2762017, 16153775, 85723545, 0⟩,
  ⟨46932403, 2874024, 16775544, 91398024, 0⟩,
  ⟨47565678, 2982213, 17392718, 97457646, 0⟩,
  ⟨48148148, 3085282, 17997718, 103868126, 0⟩,
  ⟨48674923, 3181623, 18580103, 110556822, 0⟩,
  ⟨49139337, 3269177, 19125295, 117393661, 0⟩,
  ⟨49531514, 3345136, 19612233, 124162932, 0⟩,
  ⟨49834365, 3405130, 20007509, 130518373, 0⟩,
  ⟨50000000, 3438455, 20232590, 135889773, 0⟩,
  ⟨54875976, 4424991, 20232590, 0, 3438454⟩,
  ⟨56110152, 4651421, 16460813, -305610894, 4424990⟩,
  ⟨57330805, 4832750, 13249505, -263081133, 4651420⟩,
  ⟨58537855, 4975978, 10482475, -229239037, 4832749⟩,
  ⟨59731217, 5086713, 8076152, -201642260, 4975977⟩,
  ⟨60910808, 5169546, 5968210, -178701061, 5086712⟩,
  ⟨62076539, 5228293, 4110830, -159331756, 5169545⟩,
  ⟨63228322, 5266171, 2466451, -142768075, 5228292⟩,
  ⟨64366066, 5285919, 1005003, -128451360, 5266170⟩,
  ⟨65489675, 5289891, -297979, -115964000, 5285918⟩,
  ⟨66599054, 5280112, -1464841, -105181503, 5280111⟩,
  ⟨67694104, 5258335, -2512446, -95667240, 5258334⟩,
  ⟨68774723, 5226096, -3454308, -87159472, 5226095⟩,
  ⟨69840806, 5184751, -4302020, -79516467, 5184750⟩,
  ⟨70892247, 5135503, -5065598, -72621978, 5135502⟩,
  ⟨71928934, 5079421, -5753749, -66379771, 5079420⟩,
  ⟨72950753, 5017458, -6374091, -60709534, 5017457⟩,
  ⟨73957588, 4950466, -6933325, -55543700, 4950465⟩,
  ⟨74949316, 4879206, -7437372, -50825056, 4879205⟩,
  ⟨75925813, 4804363, -7891491, -46504835, 4804362⟩,
  ⟨76886951, 4726549, -8300372, -42541254, 4726548⟩,
  ⟨77832595, 4646317, -8668212, -38898286, 4646316⟩,
  ⟨78762608, 4564164, -8998783, -35544757, 4564163⟩,
  ⟨79676846, 4480537, -9295486, -32453551, 4480536⟩,
  ⟨80575163, 4395839, -9561397, -29600992, 4395838⟩,
  ⟨81457404, 4310434, -9799305, -26966308, 4310433⟩,
  ⟨82323411, 4224651, -10011748, -24531224, 4224650⟩,
  ⟨83173017, 4138786, -10201037, -22279598, 4138785⟩,
  ⟨84006050, 4053107, -10369286, -20197129, 4053106⟩,
  ⟨84822332, 3967855, -10518430, -18271099, 3967854⟩,
  ⟨85621674, 3883249, -10650243, -16490148, 3883248⟩,
  ⟨86403881, 3799487, -10766355, -14844118, 3799486⟩,
  ⟨87168749, 3716748, -10868266, -13323871, 3716747⟩,
  ⟨87916063, 3635195, -10957355, -11921168, 3635194⟩,
  ⟨88645598, 3554974, -11034895, -10628553, 3554973⟩,
  ⟨89357117, 3476219, -11102058, -9439244, 3476218⟩,
  ⟨90050373, 3399052, -11159925, -8347042, 3399051⟩,
  ⟨90725101, 3323585, -11209493, -7346254, 3323584⟩,
  ⟨91381024, 3249921, -11251680, -6431627, 3249920⟩,
  ⟨92017846, 3178154, -11287332, -5598279, 3178153⟩,
  ⟨92635254, 3108372, -11317225, -4841649, 3108371⟩,
  ⟨93232914, 3040659, -11342073, -4157435, 3040658⟩,
  ⟨93810467, 2975093, -11362528, -3541559, 2975092⟩,
  ⟨94367529, 2911750, -11379185, -2990125, 2911749⟩,
  ⟨94903685, 2850703, -11392586, -2499373, 2850702⟩,
  ⟨95418488, 2792026, -11403221, -2065652, 2792025⟩,
  ⟨95911448, 2735792, -11411530, -1685388, 2735791⟩,
  ⟨96382031, 2682076, -11417907, -1355056, 2682075⟩,
  ⟨96829649, 2630956, -11422702, -1071160, 2630955⟩,
  ⟨97253648, 2582516, -11426223, -830205, 2582515⟩,
  ⟨97653296, 2536846, -11428736, -628691, 2536845⟩,
  ⟨98027766, 2494045, -11430471, -463094, 2494044⟩,
  ⟨98376110, 2454225, -11431621, -329864, 2454224⟩,
  ⟨98697223, 2417515, -11432345, -225422, 2417514⟩,
  ⟨98989799, 2384066, -11432773, -146165, 2384065⟩,
  ⟨99252246, 2354060, -11433006, -88481, 2354059⟩,
  ⟨99482563, 2327727, -11433119, -48768, 2327726⟩,
  ⟨99678109, 2305369, -11433165, -23470, 2305368⟩,
  ⟨99835124, 2287417, -11433180, -9119, 2287416⟩,
  ⟨99947464, 2274572, -11433183, -2399, 2274571⟩,
  ⟨100000000, 2268565, -11433184, -244, 2268564⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid7 : stepsOK 12688629 14386541 0 0 0 table7 = true := by decide +kernel
def table8 : List Row := [
  ⟨1657373, 2359, 284688, 17177081, 0⟩,
  ⟨3296017, 9397, 574407, 17680422, 0⟩,
  ⟨4915717, 21089, 869321, 18207941, 0⟩,
  ⟨6516247, 37405, 1169600, 18761236, 0⟩,
  ⟨8097376, 58315, 1475422, 19342037, 0⟩,
  ⟨9658862, 83785, 1786973, 19952221, 0⟩,
  ⟨11200455, 113779, 2104445, 20593824, 0⟩,
  ⟨12721896, 148258, 2428041, 21269059, 0⟩,
  ⟨14222912, 187179, 2757969, 21980334, 0⟩,
  ⟨15703224, 230496, 3094447, 22730270, 0⟩,
  ⟨17162536, 278158, 3437702, 23521727, 0⟩,
  ⟨18600543, 330110, 3787969, 24357822, 0⟩,
  ⟨20016923, 386293, 4145491, 25241966, 0⟩,
  ⟨21411342, 446643, 4510520, 26177883, 0⟩,
  ⟨22783447, 511089, 4883316, 27169655, 0⟩,
  ⟨24132871, 579555, 5264147, 28221751, 0⟩,
  ⟨25459225, 651956, 5653286, 29339074, 0⟩,
  ⟨26762100, 728202, 6051014, 30527002, 0⟩,
  ⟨28041066, 808192, 6457615, 31791439, 0⟩,
  ⟨29295667, 891817, 6873375, 33138871, 0⟩,
  ⟨30525420, 978957, 7298579, 34576423, 0⟩,
  ⟨31729813, 1069479, 7733508, 36111918, 0⟩,
  ⟨32908300, 1163239, 8178433, 37753948, 0⟩,
  ⟨34060299, 1260076, 8633610, 39511935, 0⟩,
  ⟨35185185, 1359813, 9099270, 41396195, 0⟩,
  ⟨36282289, 1462254, 9575610, 43417997, 0⟩,
  ⟨37350889, 1567181, 10062780, 45589616, 0⟩,
  ⟨38390203, 1674353, 10560864, 47924349, 0⟩,
  ⟨39399381, 1783499, 11069858, 50436514, 0⟩,
  ⟨40377496, 1894316, 11589641, 53141379, 0⟩,
  ⟨41323526, 2006465, 12119938, 56055029, 0⟩,
  ⟨42236344, 2119564, 12660272, 59194075, 0⟩,
  ⟨43114696, 2233179, 13209902, 62575229, 0⟩,
  ⟨43957172, 2346819, 13767743, 66214586, 0⟩,
  ⟨44762172, 2459921, 14332261, 70126539, 0⟩,
  ⟨45527864, 2571840, 14901339, 74322164, 0⟩,
  ⟨46252115, 2681829, 15472098, 78806898, 0⟩,
  ⟨46932403, 2789017, 16040663, 83577145, 0⟩,
  ⟨47565678, 2892375, 16601842, 88615515, 0⟩,
  ⟨48148148, 2990668, 17148688, 93884103, 0⟩,
  ⟨48674923, 3082380, 17671855, 99315117, 0⟩,
  ⟨49139337, 3165580, 18158550, 104797795, 0⟩,
  ⟨49531514, 3237640, 18590569, 110159194, 0⟩,
  ⟨49834365, 3294469, 18939250, 115133166, 0⟩,
  ⟨50000000, 3326002, 19136840, 119292687, 0⟩,
  ⟨55499366, 4378406, 19136840, 0, 3326001⟩,
  ⟨56716492, 4589572, 15562416, -293677327, 4378405⟩,
  ⟨57920282, 4758521, 12507249, -253795598, 4589571⟩,
  ⟨59110656, 4891686, 9866507, -221841301, 4758520⟩,
  ⟨60287532, 4994254, 7564053, -195641166, 4891685⟩,
  ⟨61450826, 5070488, 5542674, -173763359, 4994253⟩,
  ⟨62600453, 5123950, 3758192, -155222626, 5070487⟩,
  ⟨63736324, 5157650, 2175734, -139316620, 5123949⟩,
  ⟨64858350, 5174160, 767253, -125530091, 5157649⟩,
  ⟨65966436, 5175695, -490155, -113475664, 5174159⟩,
  ⟨67060489, 5164163, -1617969, -103085827, 5164162⟩,
  ⟨68140411, 5141217, -2631548, -93856642, 5141216⟩,
  ⟨69206101, 5108312, -3543674, -85590095, 5108311⟩,
  ⟨70257457, 5066736, -4365335, -78152416, 5066735⟩,
  ⟨71294372, 5017630, -5106042, -71433642, 5017629⟩,
  ⟨72316737, 4962012, -5774082, -65342521, 4962011⟩,
  ⟨73324440, 4900790, -6376716, -59802716, 4900789⟩,
  ⟨74317365, 4834775, -6920342, -54749909, 4834774⟩,
  ⟨75295392, 4764694, -7410623, -50129530, 4764693⟩,
  ⟨76258399, 4691201, -7852595, -45894980, 4691200⟩,
  ⟨77206258, 4614882, -8250756, -42006271, 4614881⟩,
  ⟨78138838, 4536266, -8609137, -38428889, 4536265⟩,
  ⟨79056003, 4455828, -8931364, -35132922, 4455827⟩,
  ⟨79957611, 4373997, -9220711, -32092315, 4373996⟩,
  ⟨80843518, 4291160, -9480143, -29284294, 4291159⟩,
  ⟨81713571, 4207667, -9712351, -26688849, 4207666⟩,
  ⟨82567613, 4123833, -9919784, -24288375, 4123832⟩,
  ⟨83405482, 4039943, -10104680, -22067297, 4039942⟩,
  ⟨84227007, 3956255, -10269082, -20011790, 3956254⟩,
  ⟨85032012, 3873001, -10414865, -18109564, 3873000⟩,
  ⟨85820311, 3790392, -10543749, -16349630, 3790391⟩,
  ⟨86591712, 3708619, -10657316, -14722147, 3708618⟩,
  ⟨87346013, 3627854, -10757022, -13218261, 3627853⟩,
  ⟨88083003, 3548254, -10844208, -11829981, 3548253⟩,
  ⟨88802459, 3469961, -10920112, -10550061, 3469960⟩,
  ⟨89504149, 3393104, -10985874, -9371914, 3393103⟩,
  ⟨90187827, 3317802, -11042548, -8289506, 3317801⟩,
  ⟨90853234, 3244162, -11091105, -7297300, 3244161⟩,
  ⟨91500095, 3172284, -11132441, -6390171, 3172283⟩,
  ⟨92128120, 3102259, -11167381, -5563360, 3102258⟩,
  ⟨92736999, 3034173, -11196683, -4812407, 3034172⟩,
  ⟨93326401, 2968107, -11221044, -4133108, 2968106⟩,
  ⟨93895975, 2904137, -11241102, -3521472, 2904136⟩,
  ⟨94445342, 2842337, -11257439, -2973674, 2842336⟩,
  ⟨94974091, 2782778, -11270584, -2486024, 2782777⟩,
  ⟨95481782, 2725531, -11281017, -2054935, 2725530⟩,
  ⟨95967932, 2670668, -11289170, -1676887, 2670667⟩,
  ⟨96432014, 2618262, -11295428, -1348406, 2618261⟩,
  ⟨96873448, 2568389, -11300134, -1066040, 2568388⟩,
  ⟨97291589, 2521131, -11303590, -826336, 2521130⟩,
  ⟨97685716, 2476575, -11306057, -625832, 2476574⟩,
  ⟨98055013, 2434818, -11307760, -461037, 2434817⟩,
  ⟨98398544, 2395970, -11308889, -328430, 2395969⟩,
  ⟨98715221, 2360156, -11309600, -224462, 2360155⟩,
  ⟨99003755, 2327523, -11310020, -145555, 2327522⟩,
  ⟨99262576, 2298249, -11310249, -88118, 2298248⟩,
  ⟨99489712, 2272559, -11310360, -48572, 2272558⟩,
  ⟨99682556, 2250747, -11310406, -23377, 2250746⟩,
  ⟨99837402, 2233233, -11310421, -9083, 2233232⟩,
  ⟨99948190, 2220702, -11310424, -2389, 2220701⟩,
  ⟨100000000, 2214842, -11310425, -243, 2214841⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid8 : stepsOK 14386541 16434217 0 0 0 table8 = true := by decide +kernel
def table9 : List Row := [
  ⟨1657373, 2301, 277741, 16757942, 0⟩,
  ⟨3296017, 9166, 560188, 17236676, 0⟩,
  ⟨4915717, 20566, 847485, 17737672, 0⟩,
  ⟨6516247, 36469, 1139779, 18262344, 0⟩,
  ⟨8097376, 56841, 1437224, 18812214, 0⟩,
  ⟨9658862, 81646, 1739979, 19388929, 0⟩,
  ⟨11200455, 110845, 2048209, 19994267, 0⟩,
  ⟨12721896, 144395, 2362084, 20630150, 0⟩,
  ⟨14222912, 182249, 2681780, 21298663, 0⟩,
  ⟨15703224, 224358, 3007479, 22002061, 0⟩,
  ⟨17162536, 270668, 3339367, 22742792, 0⟩,
  ⟨18600543, 321120, 3677636, 23523510, 0⟩,
  ⟨20016923, 375651, 4022483, 24347098, 0⟩,
  ⟨21411342, 434192, 4374109, 25216689, 0⟩,
  ⟨22783447, 496669, 4732718, 26135689, 0⟩,
  ⟨24132871, 563001, 5098517, 27107799, 0⟩,
  ⟨25459225, 633100, 5471713, 28137050, 0⟩,
  ⟨26762100, 706870, 5852515, 29227824, 0⟩,
  ⟨28041066, 784206, 6241127, 30384886, 0⟩,
  ⟨29295667, 864995, 6637749, 31613423, 0⟩,
  ⟨30525420, 949112, 7042572, 32919067, 0⟩,
  ⟨31729813, 1036420, 7455774, 34307931, 0⟩,
  ⟨32908300, 1126770, 7877514, 35786644, 0⟩,
  ⟨34060299, 1219998, 8307928, 37362368, 0⟩,
  ⟨35185185, 1315922, 8747115, 39042826, 0⟩,
  ⟨36282289, 1414344, 9195131, 40836305, 0⟩,
  ⟨37350889, 1515044, 9651975, 42751651, 0⟩,
  ⟨38390203, 1617777, 10117569, 44798232, 0⟩,
  ⟨39399381, 1722273, 10591740, 46985867, 0⟩,
  ⟨40377496, 1828231, 11074192, 49324701, 0⟩,
  ⟨41323526, 1935315, 11564472, 51825011, 0⟩,
  ⟨42236344, 2043148, 12061929, 54496885, 0⟩,
  ⟨43114696, 2151306, 12565662, 57349793, 0⟩,
  ⟨43957172, 2259311, 13074449, 60391934, 0⟩,
  ⟨44762172, 2366621, 13586664, 63629314, 0⟩,
  ⟨45527864, 2472618, 14100171, 67064464, 0⟩,
  ⟨46252115, 2576592, 14612177, 70694687, 0⟩,
  ⟨46932403, 2677721, 15119057, 74509632, 0⟩,
  ⟨47565678, 2775040, 15616102, 78488034, 0⟩,
  ⟨48148148, 2867400, 16097183, 82593293, 0⟩,
  ⟨48674923, 2953399, 16554252, 86767515, 0⟩,
  ⟨49139337, 3031259, 16976512, 90923345, 0⟩,
  ⟨49531514, 3098567, 17348813, 94931948, 0⟩,
  ⟨49834365, 3151560, 17647433, 98602949, 0⟩,
  ⟨50000000, 3180929, 17815781, 101638065, 0⟩,
  ⟨56242477, 4293075, 17815781, 0, 3180928⟩,
  ⟨57439278, 4487457, 14667845, -263029189, 4293074⟩,
  ⟨58622966, 4643936, 11771388, -244697663, 4487456⟩,
  ⟨59793462, 4767022, 9260097, -214549250, 4643935⟩,
  ⟨60950686, 4861480, 7064835, -189700682, 4767021⟩,
  ⟨62094555, 4931245, 5133278, -168861718, 4861479⟩,
  ⟨63224984, 4979616, 3424785, -151136606, 4931244⟩,
  ⟨64341887, 5009392, 1907112, -135882183, 4979615⟩,
  ⟨65445176, 5022969, 554218, -122623637, 5009391⟩,
  ⟨66534759, 5022417, -655377, -111014423, 5022416⟩,
  ⟨67610543, 5009522, -1741927, -101000735, 5009521⟩,
  ⟨68672431, 4985834, -2719501, -92059955, 4985833⟩,
  ⟨69720325, 4952722, -3600129, -84037801, 4952721⟩,
  ⟨70754124, 4911399, -4394174, -76808358, 4911398⟩,
  ⟨71773724, 4862943, -5110625, -70267849, 4862942⟩,
  ⟨72779016, 4808315, -5757330, -64329975, 4808314⟩,
  ⟨73769892, 4748374, -6341178, -58922404, 4748373⟩,
  ⟨74746236, 4683889, -6868248, -53984037, 4683888⟩,
  ⟨75707932, 4615550, -7343932, -49462973, 4615549⟩,
  ⟨76654857, 4543976, -7773030, -45314822, 4543975⟩,
  ⟨77586888, 4469726, -8159837, -41501416, 4469725⟩,
  ⟨78503895, 4393302, -8508206, -37989773, 4393301⟩,
  ⟨79405744, 4315157, -8821610, -34751267, 4315156⟩,
  ⟨80292297, 4235700, -9103188, -31760936, 4235699⟩,
  ⟨81163410, 4155300, -9355785, -28996927, 4155299⟩,
  ⟨82018934, 4074291, -9581986, -26440037, 4074290⟩,
  ⟨82858715, 3992974, -9784150, -24073335, 3992973⟩,
  ⟨83682592, 3911621, -9964430, -21881834, 3911620⟩,
  ⟨84490399, 3830479, -10124798, -19852222, 3830478⟩,
  ⟨85281961, 3749771, -10267063, -17972641, 3749770⟩,
  ⟨86057096, 3669699, -10392887, -16232493, 3669698⟩,
  ⟨86815615, 3590446, -10503800, -14622271, 3590445⟩,
  ⟨87557320, 3512177, -10601212, -13133419, 3512176⟩,
  ⟨88282003, 3435043, -10686422, -11758202, 3435042⟩,
  ⟨88989446, 3359180, -10760630, -10489608, 3359179⟩,
  ⟨89679418, 3284712, -10824945, -9321251, 3284711⟩,
  ⟨90351680, 3211753, -10880389, -8247282, 3211752⟩,
  ⟨91005975, 3140407, -10927906, -7262316, 3140406⟩,
  ⟨91642034, 3070770, -10968369, -6361379, 3070769⟩,
  ⟨92259572, 3002930, -11002580, -5539834, 3002929⟩,
  ⟨92858283, 2936970, -11031279, -4793335, 2936969⟩,
  ⟨93437843, 2872967, -11055145, -4117784, 2872966⟩,
  ⟨93997906, 2810996, -11074800, -3509277, 2810995⟩,
  ⟨94538098, 2751127, -11090812, -2964072, 2751126⟩,
  ⟨95058018, 2693430, -11103699, -2478555, 2693429⟩,
  ⟨95557231, 2637973, -11113929, -2049202, 2637972⟩,
  ⟨96035263, 2584825, -11121925, -1672552, 2584824⟩,
  ⟨96491595, 2534058, -11128064, -1345182, 2534057⟩,
  ⟨96925658, 2485745, -11132682, -1063688, 2485744⟩,
  ⟨97336816, 2439965, -11136073, -824658, 2439964⟩,
  ⟨97724362, 2396802, -11138494, -624664, 2396801⟩,
  ⟨98087492, 2356351, -11140166, -460247, 2356350⟩,
  ⟨98425286, 2318718, -11141274, -327916, 2318717⟩,
  ⟨98736675, 2284024, -11141972, -224141, 2284023⟩,
  ⟨99020391, 2252411, -11142385, -145364, 2252410⟩,
  ⟨99274890, 2224053, -11142609, -88012, 2224052⟩,
  ⟨99498233, 2199166, -11142718, -48518, 2199165⟩,
  ⟨99687857, 2178036, -11142763, -23353, 2178035⟩,
  ⟨99840117, 2161070, -11142777, -9074, 2161069⟩,
  ⟨99949055, 2148931, -11142780, -2387, 2148930⟩,
  ⟨100000000, 2143254, -11142781, -243, 2143253⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid9 : stepsOK 16434217 19346397 0 0 0 table9 = true := by decide +kernel
def table10 : List Row := [
  ⟨1657373, 2192, 264522, 15960326, 0⟩,
  ⟨3296017, 8727, 533161, 16393984, 0⟩,
  ⟨4915717, 19572, 806024, 16846548, 0⟩,
  ⟨6516247, 34690, 1083221, 17319123, 0⟩,
  ⟨8097376, 54043, 1364865, 17812893, 0⟩,
  ⟨9658862, 77589, 1651071, 18329123, 0⟩,
  ⟨11200455, 105283, 1941956, 18869171, 0⟩,
  ⟨12721896, 137078, 2237640, 19434493, 0⟩,
  ⟨14222912, 172921, 2538243, 20026650, 0⟩,
  ⟨15703224, 212757, 2843887, 20647315, 0⟩,
  ⟨17162536, 256526, 3154695, 21298286, 0⟩,
  ⟨18600543, 304163, 3470790, 21981489, 0⟩,
  ⟨20016923, 355599, 3792294, 22698994, 0⟩,
  ⟨21411342, 410759, 4119327, 23453018, 0⟩,
  ⟨22783447, 469562, 4452006, 24245941, 0⟩,
  ⟨24132871, 531921, 4790445, 25080312, 0⟩,
  ⟨25459225, 597742, 5134751, 25958863, 0⟩,
  ⟨26762100, 666923, 5485022, 26884514, 0⟩,
  ⟨28041066, 739353, 5841346, 27860384, 0⟩,
  ⟨29295667, 814912, 6203797, 28889800, 0⟩,
  ⟨30525420, 893470, 6572431, 29976296, 0⟩,
  ⟨31729813, 974885, 6947281, 31123620, 0⟩,
  ⟨32908300, 1059003, 7328353, 32335727, 0⟩,
  ⟨34060299, 1145656, 7715617, 33616769, 0⟩,
  ⟨35185185, 1234660, 8109001, 34971076, 0⟩,
  ⟨36282289, 1325814, 8508381, 36403119, 0⟩,
  ⟨37350889, 1418899, 8913567, 37917467, 0⟩,
  ⟨38390203, 1513673, 9324290, 39518710, 0⟩,
  ⟨39399381, 1609870, 9740185, 41211357, 0⟩,
  ⟨40377496, 1707197, 10160771, 42999697, 0⟩,
  ⟨41323526, 1805329, 10585421, 44887609, 0⟩,
  ⟨42236344, 1903907, 11013334, 46878297, 0⟩,
  ⟨43114696, 2002532, 11443497, 48973960, 0⟩,
  ⟨43957172, 2100756, 11874636, 51175337, 0⟩,
  ⟨44762172, 2198079, 12305159, 53481122, 0⟩,
  ⟨45527864, 2293936, 12733082, 55887194, 0⟩,
  ⟨46252115, 2387686, 13155940, 58385655, 0⟩,
  ⟨46932403, 2478594, 13570667, 60963552, 0⟩,
  ⟨47565678, 2565808, 13973437, 63601273, 0⟩,
  ⟨48148148, 2648323, 14359442, 66270455, 0⟩,
  ⟨48674923, 2724921, 14722554, 68931239, 0⟩,
  ⟨49139337, 2794065, 15054742, 71528529, 0⟩,
  ⟨49531514, 2853675, 15344899, 73986268, 0⟩,
  ⟨49834365, 2900496, 15575662, 76197184, 0⟩,
  ⟨50000000, 2926401, 15704852, 77997075, 0⟩,
  ⟨57283281, 4070229, 15704852, 0, 2926400⟩,
  ⟨58451615, 4239267, 13231866, -211667694, 4070228⟩,
  ⟨59607148, 4378866, 10930052, -199199245, 4239266⟩,
  ⟨60749803, 4491512, 8786642, -187581529, 4378865⟩,
  ⟨61879502, 4579496, 6790023, -176739020, 4491511⟩,
  ⟨62996163, 4644984, 4939232, -165743276, 4579495⟩,
  ⟨64099704, 4690444, 3299776, -148563181, 4644983⟩,
  ⟨65190041, 4718472, 1841428, -133751957, 4690443⟩,
  ⟨66267087, 4731295, 539738, -120857393, 4718471⟩,
  ⟨67330754, 4730838, -625487, -109547872, 4730837⟩,
  ⟨68380949, 4718766, -1673395, -99782163, 4718765⟩,
  ⟨69417579, 4696526, -2617249, -91050173, 4696525⟩,
  ⟨70440549, 4665398, -3468405, -83204380, 4665397⟩,
  ⟨71449758, 4626517, -4236659, -76124279, 4626516⟩,
  ⟨72445106, 4580894, -4930521, -69710455, 4580893⟩,
  ⟨73426487, 4529430, -5557429, -63880150, 4529429⟩,
  ⟨74393794, 4472932, -6123923, -58563934, 4472931⟩,
  ⟨75346915, 4412124, -6635779, -53703111, 4412123⟩,
  ⟨76285736, 4347655, -7098128, -49247776, 4347654⟩,
  ⟨77210138, 4280110, -7515544, -45155202, 4280109⟩,
  ⟨78120000, 4210015, -7892124, -41388644, 4210014⟩,
  ⟨79015196, 4137845, -8231550, -37916309, 4137844⟩,
  ⟨79895593, 4064029, -8537141, -34710582, 4064028⟩,
  ⟨80761059, 3988953, -8811904, -31747394, 3988952⟩,
  ⟨81611451, 3912968, -9058566, -29005619, 3912967⟩,
  ⟨82446626, 3836390, -9279610, -26466718, 3836389⟩,
  ⟨83266433, 3759504, -9477301, -24114319, 3759503⟩,
  ⟨84070713, 3682570, -9653712, -21933920, 3682569⟩,
  ⟨84859306, 3605822, -9810742, -19912650, 3605821⟩,
  ⟨85632040, 3529472, -9950136, -18039023, 3529471⟩,
  ⟨86388738, 3453712, -10073499, -16302780, 3453711⟩,
  ⟨87129215, 3378717, -10182310, -14694704, 3378716⟩,
  ⟨87853278, 3304644, -10277934, -13206506, 3304643⟩,
  ⟨88560724, 3231637, -10361630, -11830683, 3231636⟩,
  ⟨89251339, 3159826, -10434562, -10560433, 3159825⟩,
  ⟨89924901, 3089329, -10497807, -9389560, 3089328⟩,
  ⟨90581172, 3020255, -10552359, -8312378, 3020254⟩,
  ⟨91219904, 2952704, -10599138, -7323659, 2952703⟩,
  ⟨91840834, 2886767, -10638993, -6418562, 2886766⟩,
  ⟨92443683, 2822528, -10672708, -5592575, 2822527⟩,
  ⟨93028153, 2760066, -10701005, -4841463, 2760065⟩,
  ⟨93593929, 2699455, -10724549, -4161223, 2699454⟩,
  ⟨94140670, 2640766, -10743948, -3548039, 2640765⟩,
  ⟨94668013, 2584066, -10759760, -2998251, 2584065⟩,
  ⟨95175567, 2529422, -10772492, -2508306, 2529421⟩,
  ⟨95662905, 2476898, -10782603, -2074740, 2476897⟩,
  ⟨96129567, 2426561, -10790509, -1694142, 2426560⟩,
  ⟨96575045, 2378478, -10796582, -1363127, 2378477⟩,
  ⟨96998783, 2332719, -10801152, -1078320, 2332718⟩,
  ⟨97400162, 2289358, -10804509, -836332, 2289357⟩,
  ⟨97778490, 2248476, -10806907, -633746, 2248475⟩,
  ⟨98132982, 2210163, -10808563, -467107, 2210162⟩,
  ⟨98462742, 2174518, -10809661, -332916, 2174517⟩,
  ⟨98766725, 2141657, -10810353, -227631, 2141656⟩,
  ⟨99043692, 2111715, -10810762, -147671, 2111714⟩,
  ⟨99292138, 2084855, -10810985, -89433, 2084854⟩,
  ⟨99510168, 2061283, -10811093, -49313, 2061282⟩,
  ⟨99695282, 2041270, -10811137, -23741, 2041269⟩,
  ⟨99843920, 2025200, -10811151, -9226, 2025199⟩,
  ⟨99950267, 2013702, -10811154, -2428, 2013701⟩,
  ⟨100000000, 2008325, -10811155, -247, 2008324⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid10 : stepsOK 19346397 25310717 0 0 0 table10 = true := by decide +kernel
def table11 : List Row := [
  ⟨1657373, 1872, 225911, 13630708, 0⟩,
  ⟨3296017, 7446, 454432, 13945759, 0⟩,
  ⟨4915717, 16678, 685594, 14271903, 0⟩,
  ⟨6516247, 29522, 919425, 14609622, 0⟩,
  ⟨8097376, 45929, 1155952, 14959420, 0⟩,
  ⟨9658862, 65846, 1395200, 15321823, 0⟩,
  ⟨11200455, 89219, 1637189, 15697380, 0⟩,
  ⟨12721896, 115989, 1881938, 16086661, 0⟩,
  ⟨14222912, 146094, 2129459, 16490258, 0⟩,
  ⟨15703224, 179469, 2379761, 16908787, 0⟩,
  ⟨17162536, 216043, 2632847, 17342884, 0⟩,
  ⟨18600543, 255743, 2888714, 17793207, 0⟩,
  ⟨20016923, 298489, 3147351, 18260432, 0⟩,
  ⟨21411342, 344198, 3408738, 18745254, 0⟩,
  ⟨22783447, 392781, 3672846, 19248383, 0⟩,
  ⟨24132871, 444143, 3939634, 19770538, 0⟩,
  ⟨25459225, 498183, 4209049, 20312451, 0⟩,
  ⟨26762100, 554793, 4481022, 20874851, 0⟩,
  ⟨28041066, 613858, 4755468, 21458464, 0⟩,
  ⟨29295667, 675256, 5032283, 22064002, 0⟩,
  ⟨30525420, 738856, 5311340, 22692156, 0⟩,
  ⟨31729813, 804518, 5592488, 23343576, 0⟩,
  ⟨32908300, 872092, 5875547, 24018862, 0⟩,
  ⟨34060299, 941418, 6160304, 24718543, 0⟩,
  ⟨35185185, 1012324, 6446509, 25443053, 0⟩,
  ⟨36282289, 1084625, 6733870, 26192702, 0⟩,
  ⟨37350889, 1158122, 7022046, 26967648, 0⟩,
  ⟨38390203, 1232602, 7310641, 27767851, 0⟩,
  ⟨39399381, 1307835, 7599195, 28593033, 0⟩,
  ⟨40377496, 1383572, 7887177, 29442613, 0⟩,
  ⟨41323526, 1459543, 8173972, 30315651, 0⟩,
  ⟨42236344, 1535456, 8458869, 31210760, 0⟩,
  ⟨43114696, 1610993, 8741048, 32126022, 0⟩,
  ⟨43957172, 1685807, 9019561, 33058876, 0⟩,
  ⟨44762172, 1759516, 9293309, 34005988, 0⟩,
  ⟨45527864, 1831699, 9561018, 34963096, 0⟩,
  ⟨46252115, 1901886, 9821204, 35924839, 0⟩,
  ⟨46932403, 1969551, 10072124, 36884522, 0⟩,
  ⟨47565678, 2034093, 10311716, 37833853, 0⟩,
  ⟨48148148, 2094813, 10537496, 38762575, 0⟩,
  ⟨48674923, 2150872, 10746404, 39657974, 0⟩,
  ⟨49139337, 2201216, 10934510, 40504139, 0⟩,
  ⟨49531514, 2244416, 11096403, 41280657, 0⟩,
  ⟨49834365, 2278213, 11223479, 41959960, 0⟩,
  ⟨50000000, 2296861, 11293873, 42500034, 0⟩,
  ⟨59358127, 3353755, 11293873, 0, 2296860⟩,
  ⟨60469713, 3470322, 9679305, -145248984, 3353754⟩,
  ⟨61569119, 3568452, 8172243, -137079584, 3470321⟩,
  ⟨62656273, 3649648, 6765128, -129431018, 3568451⟩,
  ⟨63731099, 3715299, 5451044, -122260146, 3649647⟩,
  ⟨64793521, 3766692, 4223646, -115528280, 3715298⟩,
  ⟨65843461, 3805018, 3077104, -109200623, 3766691⟩,
  ⟨66880838, 3831383, 2006055, -103245815, 3805017⟩,
  ⟨67905570, 3846813, 1005552, -97635544, 3831382⟩,
  ⟨68917572, 3852260, 71027, -92344179, 3846812⟩,
  ⟨69916757, 3848609, -801746, -87348486, 3848608⟩,
  ⟨70903036, 3836682, -1616683, -82627357, 3836681⟩,
  ⟨71876317, 3817245, -2377415, -78161582, 3817244⟩,
  ⟨72836507, 3791009, -3087319, -73933651, 3791008⟩,
  ⟨73783508, 3758636, -3749534, -69927568, 3758635⟩,
  ⟨74717222, 3720743, -4366988, -66128716, 3720742⟩,
  ⟨75637544, 3677915, -4940017, -62263937, 3677914⟩,
  ⟨76544370, 3630767, -5458248, -57147737, 3630766⟩,
  ⟨77437590, 3579920, -5926828, -52459542, 3579919⟩,
  ⟨78317093, 3525930, -6350336, -48153045, 3525929⟩,
  ⟨79182761, 3469301, -6732863, -44188580, 3469300⟩,
  ⟨80034474, 3410486, -7078080, -40532074, 3410485⟩,
  ⟨80872109, 3349894, -7389296, -37154069, 3349893⟩,
  ⟨81695537, 3287894, -7669501, -34028983, 3287893⟩,
  ⟨82504624, 3224821, -7921407, -31134496, 3224820⟩,
  ⟨83299233, 3160978, -8147482, -28451073, 3160977⟩,
  ⟨84079219, 3096639, -8349979, -25961537, 3096638⟩,
  ⟨84844434, 3032051, -8530959, -23650757, 3032050⟩,
  ⟨85594723, 2967438, -8692312, -21505330, 2967437⟩,
  ⟨86329923, 2903004, -8835775, -19513347, 2903003⟩,
  ⟨87049867, 2838933, -8962948, -17664211, 2838932⟩,
  ⟨87754378, 2775392, -9075307, -15948435, 2775391⟩,
  ⟨88443272, 2712532, -9174216, -14357520, 2712531⟩,
  ⟨89116355, 2650490, -9260935, -12883806, 2650489⟩,
  ⟨89773426, 2589390, -9336633, -11520375, 2589389⟩,
  ⟨90414271, 2529345, -9402390, -10260933, 2529344⟩,
  ⟨91038665, 2470459, -9459209, -9099738, 2470458⟩,
  ⟨91646373, 2412826, -9508018, -8031522, 2412825⟩,
  ⟨92237143, 2356532, -9549676, -7051418, 2356531⟩,
  ⟨92810710, 2301656, -9584979, -6154904, 2301655⟩,
  ⟨93366792, 2248273, -9614662, -5337735, 2248272⟩,
  ⟨93905086, 2196451, -9639402, -4595905, 2196450⟩,
  ⟨94425271, 2146255, -9659823, -3925598, 2146254⟩,
  ⟨94927000, 2097747, -9676497, -3323137, 2097746⟩,
  ⟨95409900, 2050986, -9689946, -2784953, 2050985⟩,
  ⟨95873568, 2006032, -9700646, -2307543, 2006031⟩,
  ⟨96317562, 1962943, -9709027, -1887445, 1962942⟩,
  ⟨96741403, 1921778, -9715475, -1521203, 1921777⟩,
  ⟨97144559, 1882599, -9720335, -1205339, 1882598⟩,
  ⟨97526442, 1845471, -9723911, -936338, 1845470⟩,
  ⟨97886393, 1810465, -9726469, -710624, 1810464⟩,
  ⟨98223667, 1777657, -9728239, -524550, 1777656⟩,
  ⟨98537410, 1747133, -9729414, -374387, 1747132⟩,
  ⟨98826627, 1718992, -9730156, -256330, 1718991⟩,
  ⟨99090142, 1693351, -9730595, -166498, 1693350⟩,
  ⟨99326520, 1670349, -9730834, -100951, 1670348⟩,
  ⟨99533960, 1650163, -9730950, -55722, 1650162⟩,
  ⟨99710083, 1633024, -9730998, -26850, 1633023⟩,
  ⟨99851501, 1619262, -9731013, -10442, 1619261⟩,
  ⟨99952682, 1609416, -9731016, -2749, 1609415⟩,
  ⟨100000000, 1604811, -9731017, -280, 1604810⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid11 : stepsOK 25310717 46727515 0 0 0 table11 = true := by decide +kernel
def table12 : List Row := [
  ⟨1657373, 1569, 189414, 11428571, 0⟩,
  ⟨3296017, 6236, 380303, 11649224, 0⟩,
  ⟨4915717, 13953, 572657, 11875922, 0⟩,
  ⟨6516247, 24669, 766462, 12108841, 0⟩,
  ⟨8097376, 38331, 961702, 12348155, 0⟩,
  ⟨9658862, 54883, 1158356, 12594042, 0⟩,
  ⟨11200455, 74266, 1356399, 12846677, 0⟩,
  ⟨12721896, 96419, 1555802, 13106238, 0⟩,
  ⟨14222912, 121278, 1756531, 13372898, 0⟩,
  ⟨15703224, 148775, 1958546, 13646830, 0⟩,
  ⟨17162536, 178839, 2161801, 13928202, 0⟩,
  ⟨18600543, 211395, 2366244, 14217174, 0⟩,
  ⟨20016923, 246365, 2571816, 14513902, 0⟩,
  ⟨21411342, 283667, 2778448, 14818529, 0⟩,
  ⟨22783447, 323214, 2986063, 15131189, 0⟩,
  ⟨24132871, 364915, 3194575, 15451997, 0⟩,
  ⟨25459225, 408674, 3403887, 15781052, 0⟩,
  ⟨26762100, 454390, 3613890, 16118431, 0⟩,
  ⟨28041066, 501956, 3824461, 16464184, 0⟩,
  ⟨29295667, 551261, 4035463, 16818330, 0⟩,
  ⟨30525420, 602186, 4246745, 17180851, 0⟩,
  ⟨31729813, 654606, 4458136, 17551687, 0⟩,
  ⟨32908300, 708389, 4669447, 17930727, 0⟩,
  ⟨34060299, 763396, 4880467, 18317802, 0⟩,
  ⟨35185185, 819479, 5090963, 18712679, 0⟩,
  ⟨36282289, 876482, 5300674, 19115044, 0⟩,
  ⟨37350889, 934239, 5509312, 19524496, 0⟩,
  ⟨38390203, 992575, 5716556, 19940532, 0⟩,
  ⟨39399381, 1051302, 5922050, 20362535, 0⟩,
  ⟨40377496, 1110220, 6125397, 20789753, 0⟩,
  ⟨41323526, 1169117, 6326156, 21221283, 0⟩,
  ⟨42236344, 1227765, 6523836, 21656049, 0⟩,
  ⟨43114696, 1285919, 6717888, 22092780, 0⟩,
  ⟨43957172, 1343315, 6907697, 22529979, 0⟩,
  ⟨44762172, 1399666, 7092572, 22965894, 0⟩,
  ⟨45527864, 1454659, 7271732, 23398474, 0⟩,
  ⟨46252115, 1507949, 7444287, 23825330, 0⟩,
  ⟨46932403, 1559152, 7609213, 24243667, 0⟩,
  ⟨47565678, 1607833, 7765316, 24650215, 0⟩,
  ⟨48148148, 1653488, 7911172, 25041116, 0⟩,
  ⟨48674923, 1695514, 8045034, 25411764, 0⟩,
  ⟨49139337, 1733154, 8164651, 25756549, 0⟩,
  ⟨49531514, 1765374, 8266885, 26068371, 0⟩,
  ⟨49834365, 1790531, 8346648, 26337631, 0⟩,
  ⟨50000000, 1804392, 8390623, 26549399, 0⟩,
  ⟨66238834, 3166931, 8390623, 0, 1804391⟩,
  ⟨67162227, 3242075, 7885067, -54749717, 3166930⟩,
  ⟨68075503, 3311915, 7409380, -52085757, 3242074⟩,
  ⟨68978601, 3376808, 6961832, -49556894, 3311914⟩,
  ⟨69871458, 3437087, 6540811, -47154337, 3376807⟩,
  ⟨70754011, 3493065, 6144809, -44870017, 3437086⟩,
  ⟨71626195, 3545035, 5772416, -42696513, 3493064⟩,
  ⟨72487943, 3593270, 5422313, -40626996, 3545034⟩,
  ⟨73339187, 3638026, 5093263, -38655168, 3593269⟩,
  ⟨74179856, 3679543, 4784105, -36775220, 3638025⟩,
  ⟨75009878, 3718047, 4493748, -34981782, 3679542⟩,
  ⟨75829179, 3753747, 4221167, -33269888, 3718046⟩,
  ⟨76637683, 3786841, 3965397, -31634936, 3753746⟩,
  ⟨77435312, 3817513, 3725528, -30072661, 3786840⟩,
  ⟨78221985, 3845936, 3500703, -28579103, 3817512⟩,
  ⟨78997620, 3872271, 3290113, -27150587, 3845935⟩,
  ⟨79762131, 3896670, 3092993, -25783690, 3872270⟩,
  ⟨80515430, 3919275, 2908621, -24475232, 3896669⟩,
  ⟨81257427, 3940217, 2736312, -23222247, 3919274⟩,
  ⟨81988029, 3959620, 2575419, -22021972, 3940216⟩,
  ⟨82707139, 3977600, 2425327, -20871828, 3959619⟩,
  ⟨83414656, 3994264, 2285455, -19769409, 3977599⟩,
  ⟨84110479, 4009713, 2155249, -18712470, 3994263⟩,
  ⟨84794500, 4024041, 2034184, -17698906, 4009712⟩,
  ⟨85466608, 4037351, 1926767, -15982097, 4024040⟩,
  ⟨86126688, 4049757, 1832214, -14324341, 4037350⟩,
  ⟨86774622, 4061359, 1749187, -12814037, 4049756⟩,
  ⟨87410286, 4072246, 1676473, -11439037, 4061358⟩,
  ⟨88033550, 4082496, 1612972, -10188324, 4072245⟩,
  ⟨88644280, 4092178, 1557689, -9051876, 4082495⟩,
  ⟨89242337, 4101350, 1509721, -8020539, 4092177⟩,
  ⟨89827573, 4110064, 1468251, -7085937, 4101349⟩,
  ⟨90399837, 4118364, 1432539, -6240385, 4110063⟩,
  ⟨90958966, 4126288, 1401916, -5476806, 4118363⟩,
  ⟨91504794, 4133868, 1375778, -4788680, 4126287⟩,
  ⟨92037144, 4141132, 1353579, -4169977, 4133867⟩,
  ⟨92555828, 4148104, 1334827, -3615119, 4141131⟩,
  ⟨93060650, 4154802, 1319081, -3118931, 4148103⟩,
  ⟨93551402, 4161243, 1305945, -2676611, 4154801⟩,
  ⟨94027864, 4167439, 1295064, -2283690, 4161242⟩,
  ⟨94489800, 4173400, 1286120, -1936008, 4167438⟩,
  ⟨94936960, 4179134, 1278832, -1629690, 4173399⟩,
  ⟨95369078, 4184647, 1272950, -1361119, 4179133⟩,
  ⟨95785864, 4189942, 1268253, -1126915, 4184646⟩,
  ⟨96187008, 4195022, 1264546, -923925, 4189941⟩,
  ⟨96572177, 4199887, 1261660, -749195, 4195021⟩,
  ⟨96941002, 4204536, 1259447, -599965, 4199886⟩,
  ⟨97293086, 4208967, 1257779, -473648, 4204535⟩,
  ⟨97627988, 4213177, 1256547, -367824, 4208966⟩,
  ⟨97945218, 4217161, 1255658, -280225, 4213176⟩,
  ⟨98244229, 4220914, 1255033, -208726, 4217160⟩,
  ⟨98524402, 4224429, 1254608, -151338, 4220913⟩,
  ⟨98785028, 4227698, 1254331, -106197, 4224428⟩,
  ⟨99025281, 4230711, 1254159, -71562, 4227697⟩,
  ⟨99244182, 4233456, 1254058, -45802, 4230710⟩,
  ⟨99440541, 4235918, 1254004, -27401, 4233455⟩,
  ⟨99612861, 4238078, 1253978, -14945, 4235917⟩,
  ⟨99759166, 4239912, 1253967, -7128, 4238077⟩,
  ⟨99876642, 4241385, 1253963, -2750, 4239911⟩,
  ⟨99960693, 4242438, 1253962, -720, 4241384⟩,
  ⟨100000000, 4242930, 1253961, -73, 4242437⟩]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem valid12 : stepsOK 46727515 75000000 0 0 0 table12 = true := by decide +kernel
end Curve289

namespace Curve289

lemma endpoint {g p q : ℝ → ℝ} {a M : ℝ} (B : Bounds g p q a M) :
    0 < g a + (1/a - a)*p a := by
  have lo : val 0 ≤ M := by simpa [val] using B.hm.le
  rcases le_total M (val 3158148) with hi | lo
  · exact fromTable B lo hi valid0
  rcases le_total M (val 5272953) with hi | lo
  · exact fromTable B lo hi valid1
  rcases le_total M (val 6945108) with hi | lo
  · exact fromTable B lo hi valid2
  rcases le_total M (val 8409735) with hi | lo
  · exact fromTable B lo hi valid3
  rcases le_total M (val 9794890) with hi | lo
  · exact fromTable B lo hi valid4
  rcases le_total M (val 11192429) with hi | lo
  · exact fromTable B lo hi valid5
  rcases le_total M (val 12688629) with hi | lo
  · exact fromTable B lo hi valid6
  rcases le_total M (val 14386541) with hi | lo
  · exact fromTable B lo hi valid7
  rcases le_total M (val 16434217) with hi | lo
  · exact fromTable B lo hi valid8
  rcases le_total M (val 19346397) with hi | lo
  · exact fromTable B lo hi valid9
  rcases le_total M (val 25310717) with hi | lo
  · exact fromTable B lo hi valid10
  rcases le_total M (val 46727515) with hi | lo
  · exact fromTable B lo hi valid11
  have hi : M ≤ val 75000000 := by norm_num [val]; linarith only [B.hm1]
  exact fromTable B lo hi valid12

end Curve289

open OMA.S_mo_289250

namespace Curve289

private lemma monoCurve {f d : ℝ → ℝ} {a : ℝ}
    (df : ∀ t ∈ Set.Icc 0 a, HasDerivWithinAt f (d t) (Set.Icc 0 a) t)
    (hd : ∀ t ∈ Set.Icc 0 a, 0 ≤ d t) : MonotoneOn f (Set.Icc 0 a) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc 0 a)
  · exact fun t ht => (df t ht).continuousWithinAt
  · exact fun t ht => (df t (interior_subset ht)).mono interior_subset
  · exact fun t ht => hd t (interior_subset ht)

private lemma dGap {x y : ℝ → ℝ} {w a α β t : ℝ}
    (h : IsCurve w a α β x y) (ht : t ∈ Set.Icc 0 a) :
    HasDerivWithinAt (supportGap x y) (1 - x t) (Set.Icc 0 a) t := by
  obtain ⟨_, hx, hy⟩ := h.2.2 t ht
  have hd := ((hx.const_sub 1).mul (hasDerivWithinAt_id t (Set.Icc 0 a))).add
    (hy.const_sub 1)
  convert hd using 1
  · rfl
  · simp only [id_eq]
    ring

private lemma cSpeed {x y : ℝ → ℝ} {w a α β : ℝ}
    (h : IsCurve w a α β x y) (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (fun t => speed (supportGap x y t) t α β) (Set.Icc 0 a) := by
  have hA : ContinuousOn (supportGap x y) (Set.Icc 0 a) :=
    fun t ht => (dGap h ht).continuousWithinAt
  have ht : ContinuousOn (fun t : ℝ => t) (Set.Icc 0 a) := continuousOn_id
  unfold speed
  refine ContinuousOn.div continuousOn_const ?_ (fun t hmem => (h.2.2 t hmem).1.ne')
  apply ContinuousOn.sup
  · exact (hA.mul (ht.pow 2)).div (continuousOn_const.add (continuousOn_const.mul
      (ht.pow 2))) (fun t _ => (show 0 < α + β * t^2 by positivity).ne')
  · exact ((hA.add continuousOn_const).sub (continuousOn_const.mul ht)).div
      continuousOn_const (fun _ _ => hβ.ne')

private lemma firstPos {x y : ℝ → ℝ} {w a c t : ℝ}
    (h : IsCurve w a c 1 x y) (hc : 0 < c) (ht : t ∈ Set.Icc 0 a) (ht' : t ≤ 1/2) :
    0 < supportGap x y t + 1 - 2*t := by
  by_contra! hbad
  have hm := (h.2.2 t ht).1
  apply (not_le_of_gt hm)
  apply max_le
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)) (by positivity)
  · simpa using hbad

private lemma gapBounds {x y : ℝ → ℝ} {w b c : ℝ}
    (h : IsCurve w b c 1 x y) (hw : 1/2 ≤ w) (hw' : w ≤ 1) (hb : 1/2 ≤ b) :
    MonotoneOn (supportGap x y) (Set.Icc 0 b) ∧ supportGap x y (1/2) ≤ 3/4 := by
  have mx : MonotoneOn x (Set.Icc 0 b) := by
    refine monoCurve (d := fun t => speed (supportGap x y t) t c 1)
      (fun t ht => (h.2.2 t ht).2.1) ?_
    exact fun t ht => div_nonneg (by norm_num) (h.2.2 t ht).1.le
  have hbb : b ∈ Set.Icc 0 b := ⟨by linarith, le_rfl⟩
  have hxw : ∀ t ∈ Set.Icc 0 b, x t ≤ w := fun t ht =>
    (mx ht hbb ht.2).trans h.1.le
  refine ⟨monoCurve (d := fun t => 1 - x t) (fun _ ht => dGap h ht)
    (fun t ht => sub_nonneg.mpr ((hxw t ht).trans hw')), ?_⟩
  have mon : MonotoneOn (fun t => supportGap x y t - (1-w)*(t+1)) (Set.Icc 0 b) := by
    refine monoCurve (d := fun t => (1 - x t) - (1-w)) ?_ ?_
    · intro t ht
      have hh := (dGap h ht).sub
        (((hasDerivWithinAt_id t (Set.Icc 0 b)).add_const 1).const_mul (1-w))
      rw [mul_one] at hh
      exact hh
    · exact fun t ht => sub_nonneg.mpr (sub_le_sub_left (hxw t ht) 1)
  have he := mon (show 1/2 ∈ Set.Icc 0 b from ⟨by norm_num, hb⟩) hbb hb
  have hfinal : supportGap x y b = (1-w)*(b+1) := by
    rw [supportGap, h.1, h.2.1]
    ring
  dsimp only at he
  rw [hfinal] at he
  linarith

private lemma curveTerminal {x y : ℝ → ℝ} {w b c a : ℝ}
    (h : IsCurve w b c 1 x y) (ha : a ∈ Set.Icc 0 b) :
    b * x a + y a ≤ b * w + w := by
  have mon : MonotoneOn (fun t => b * x t + y t) (Set.Icc 0 b) := by
    refine monoCurve (d := fun t => b * speed (supportGap x y t) t c 1 +
      -t * speed (supportGap x y t) t c 1) ?_ ?_
    · exact fun t ht => ((h.2.2 t ht).2.1.const_mul b).add (h.2.2 t ht).2.2
    · intro t ht
      have hp : 0 < speed (supportGap x y t) t c 1 :=
        div_pos (by norm_num) (h.2.2 t ht).1
      linarith only [mul_nonneg (sub_nonneg.mpr ht.2) hp.le]
  have he := mon ha (Set.right_mem_Icc.mpr (ha.1.trans ha.2)) ha.2
  dsimp only at he
  rwa [h.1, h.2.1] at he

end Curve289

open Curve289

theorem OMA.solution : type_of% @OMA.S_mo_289250.main := by
  intro w a c hw hw' ha ha3 ha1 hc hc1 x₁ y₁ x₂ y₂ h₁ h₂
  suffices bad : x₁ 0 ≤ x₂ 0 → y₁ 0 ≤ y₂ 0 → False by
    exact ⟨fun h => lt_of_not_ge (bad h.le), fun h => lt_of_not_ge (fun hx => bad hx h.le)⟩
  intro hx hy
  have ha2 : 1/2 ≤ a := by
    by_contra! h
    nlinarith
  have hab : a ≤ 1/a := ha1.trans ((le_div_iff₀ ha).mpr (by simpa using ha1))
  have sub : Set.Icc 0 a ⊆ Set.Icc 0 (1/a) := Set.Icc_subset_Icc le_rfl hab
  have hd : 0 < 1-c := sub_pos.mpr hc1
  let g : ℝ → ℝ := fun t => (supportGap x₁ y₁ t - supportGap x₂ y₂ t) / (1-c)
  let p : ℝ → ℝ := fun t => (x₂ t - x₁ t) / (1-c)
  let q : ℝ → ℝ := fun t =>
    (speed (supportGap x₂ y₂ t) t c 1 - speed (supportGap x₁ y₁ t) t 1 c) / (1-c)
  let M := supportGap x₂ y₂ (1/2)
  have he : ∀ t, supportGap x₁ y₁ t = supportGap x₂ y₂ t + (1-c) * g t := by
    intro t
    dsimp [g]
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  obtain ⟨mon, hm'⟩ := gapBounds h₂ hw hw' (ha2.trans hab)
  have ht2 : 1/2 ∈ Set.Icc 0 (1/a) := ⟨by norm_num, ha2.trans hab⟩
  have hm : 0 < M := by
    dsimp [M]
    linarith only [firstPos h₂ hc ht2 le_rfl]
  have B : Bounds g p q a M := by
    refine ⟨ha2, ha1, hm, hm', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hh := ((dGap h₁ ht).sub ((dGap h₂ (sub ht)).mono sub)).div_const (1-c)
      rw [show (1 - x₁ t) - (1 - x₂ t) = x₂ t - x₁ t by ring] at hh
      exact hh
    · intro t ht
      exact (((h₂.2.2 t (sub ht)).2.1.mono sub).sub
        (h₁.2.2 t ht).2.1).div_const (1-c)
    · exact (((cSpeed h₂ hc zero_lt_one).mono sub).sub
        (cSpeed h₁ zero_lt_one hc)).div continuousOn_const (fun _ _ => hd.ne')
    · apply div_nonneg _ hd.le
      unfold supportGap
      linarith
    · exact div_nonneg (sub_nonneg.mpr hx) hd.le
    · intro t ht ht' hg
      dsimp only [q]
      rw [he t]
      exact slow hc hc1 hg ht.1 ht' (mon (sub ht) ht2 ht') (firstPos h₂ hc (sub ht) ht')
    · intro t ht ht' hM hg
      dsimp only [q]
      rw [he t]
      exact middle hc hc1 hg ht' (ht.2.trans ha1) hm (mon ht2 (sub ht) ht') hM
    · intro t ht ht' hg
      change _ ≤ (speed (supportGap x₂ y₂ t) t c 1 -
        speed (supportGap x₁ y₁ t) t 1 c) / (1-c)
      rw [he t]
      exact fast hc hc1 hg ht' (ht.2.trans ha1) hm (mon ht2 (sub ht) ht')
  have hp := mul_pos hd (endpoint B)
  have hf := curveTerminal h₂ (show a ∈ Set.Icc 0 (1/a) from ⟨ha.le, hab⟩)
  dsimp only [g, p, supportGap] at hp
  rw [h₁.1, h₁.2.1, mul_add, mul_div_cancel₀ _ hd.ne', mul_left_comm (1-c),
    mul_div_cancel₀ _ hd.ne'] at hp
  linarith
