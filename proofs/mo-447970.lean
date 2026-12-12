import OMAStatements.S_mo_447970

/-!
# A bounded-error asymptotic for the semicircle stack

Source: https://mathoverflow.net/questions/447970 (Dan)
Credit: @MMexicann

The leading term was suggested by the numerical experiments in the source
and the Riemann sum heuristic by mjqxxxx at https://math.stackexchange.com/questions/4709370.
Here the chord and tangent give rigorous local bounds. The extra error
telescopes using the potential u / width³ even close to the top of the arc.
-/

open MeasureTheory (volume)
open Real Set intervalIntegral OMA.S_mo_447970

namespace SemicircleStack

noncomputable def area (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, width t
noncomputable def potential (u x : ℝ) : ℝ := u / width x ^ 3

variable {x y t u : ℝ}

lemma width_cont : Continuous width := by
  unfold width
  fun_prop

lemma wsq (h : x ∈ Icc (0 : ℝ) 1) : width x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by nlinarith [h.1, h.2])

lemma wnn (x : ℝ) : 0 ≤ width x := Real.sqrt_nonneg _

lemma wpos (h : x ∈ Ico (0 : ℝ) 1) : 0 < width x :=
  Real.sqrt_pos.2 (by nlinarith [h.1, h.2])

lemma wmono (hx : 0 ≤ x) (hxy : x ≤ y) : width y ≤ width x :=
  Real.sqrt_le_sqrt (by nlinarith)

@[simp] lemma width_zero : width 0 = 1 := by simp [width]
@[simp] lemma width_one : width 1 = 0 := by simp [width]

lemma area_diff (x y : ℝ) : area y - area x = ∫ t in x..y, width t := by
  have h := integral_add_adjacent_intervals
    (width_cont.intervalIntegrable (μ := volume) 0 x) (width_cont.intervalIntegrable x y)
  unfold area
  linarith

lemma total_area : area 1 = π / 4 := by
  have he : (∫ t in (-1 : ℝ)..0, width t) = area 1 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1) width
    simp only [neg_zero] at h
    unfold area
    rw [← h]
    simp [width]
  have h := integral_add_adjacent_intervals
    (width_cont.intervalIntegrable (μ := volume) (-1) 0) (width_cont.intervalIntegrable 0 1)
  have f : (∫ t in (-1 : ℝ)..1, width t) = π / 2 := integral_sqrt_one_sub_sq
  unfold area at *
  linarith

lemma area_le (hx : x ≤ 1) : area x ≤ area 1 := by
  rw [← sub_nonneg, area_diff]
  exact intervalIntegral.integral_nonneg hx (fun t _ => wnn t)

lemma tail_le (hx : x ∈ Icc (0 : ℝ) 1) : area 1 - area x ≤ width x ^ 3 := by
  rw [area_diff]
  have h := integral_mono_on hx.2 (width_cont.intervalIntegrable (μ := volume) x 1)
    (continuous_const.intervalIntegrable x 1) (fun t ht => wmono hx.1 ht.1)
  rw [integral_const, smul_eq_mul] at h
  have hl : 1 - x ≤ width x ^ 2 := by nlinarith [wsq hx, hx.1, hx.2]
  exact h.trans (by simpa only [pow_succ] using mul_le_mul_of_nonneg_right hl (wnn x))

lemma root_before (hu : 0 < u) (hxt : x ≤ t) (ht : t ≤ 1)
    (hf : u ≤ (t - x) * width t) : ∃ z ∈ roots u x, z ≤ t := by
  have hc : Continuous (fun z : ℝ => (z - x) * width z) :=
    (continuous_id.sub continuous_const).mul width_cont
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxt hc.continuousOn
    (show u ∈ Icc ((x - x) * width x) ((t - x) * width t) from
      ⟨by simpa using hu.le, hf⟩)
  exact ⟨z, ⟨⟨hz.1, hz.2.trans ht⟩, he⟩, hz.2⟩

lemma root_least (h : (roots u x).Nonempty) : ∃ y, IsLeast (roots u x) y := by
  have hc : Continuous (fun z : ℝ => (z - x) * width z) :=
    (continuous_id.sub continuous_const).mul width_cont
  have hclosed : IsClosed (roots u x) :=
    isClosed_Icc.inter (isClosed_eq hc continuous_const)
  have hb : BddBelow (roots u x) := ⟨x, fun _ hz => hz.1.1⟩
  exact ⟨_, hclosed.csInf_mem h hb, fun _ hz => csInf_le hb hz⟩

lemma step_bounds (hu : 0 < u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hs : IsLeast (roots u x) y) :
    x < y ∧ y < 1 ∧ u ≤ 8 * width y ^ 3 := by
  have he := hs.1.2
  have hxy : x < y := lt_of_le_of_ne hs.1.1.1 (by
    rintro rfl
    simp only [sub_self, zero_mul] at he
    linarith)
  have hy : y < 1 := lt_of_le_of_ne hs.1.1.2 (by
    intro hy
    rw [hy, width_one, mul_zero] at he
    linarith)
  refine ⟨hxy, hy, ?_⟩
  have hys := wsq (x := y) ⟨hx.trans hxy.le, hy.le⟩
  have hw := wnn y
  by_cases hh : y ≤ 1 / 2
  · have hb : 1 / 2 ≤ width y := by nlinarith
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hb 3
    linarith
  let m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  have hm : (m - x) * width m < u := by
    by_contra! h
    obtain ⟨z, hz, hzm⟩ := root_before hu hxm.le (hmy.le.trans hy.le) h
    exact (hmy.not_ge ((hs.2 hz).trans hzm))
  have hm' : width m ≤ 2 * width y := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxm)
    calc
      _ ≤ u := hm.le
      _ = _ := by rw [← he]; dsimp [m]; ring
  have hms := wsq (x := m) ⟨hx.trans hxm.le, hmy.le.trans hy.le⟩
  have hsq := pow_le_pow_left₀ (wnn m) hm' 2
  have hb : y - x ≤ 8 * width y ^ 2 := by
    have hmid : m = (x+y)/2 := rfl
    rw [hmid] at hms
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) hx,
      mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ y - 1/2 by linarith)]
  rw [← he]
  nlinarith [mul_le_mul_of_nonneg_right hb hw]

lemma last_bound (hu : 0 < u) (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : ¬ (roots u x).Nonempty) : width x ^ 3 ≤ 8 * u := by
  let t := (x + 1) / 2
  have hxt : x ≤ t := by dsimp [t]; linarith [hx.2]
  have ht : t ≤ 1 := by dsimp [t]; linarith [hx.2]
  have hf : (t - x) * width t < u := by
    by_contra! h
    obtain ⟨z, hz, _⟩ := root_before hu hxt ht h
    exact hs ⟨z, hz⟩
  have hwt : width x / 2 ≤ width t := by
    have h1 := wsq (x := t) ⟨hx.1.trans hxt, ht⟩
    have h2 := wnn t
    dsimp [t] at *
    nlinarith [wsq hx, hx.2]
  have hgap : width x ^ 2 ≤ 4 * (t - x) := by
    dsimp [t]
    nlinarith [wsq hx, sq_nonneg (1 - x)]
  nlinarith [mul_le_mul_of_nonneg_right hgap (wnn x),
    mul_le_mul_of_nonneg_left hwt (sub_nonneg.mpr hxt)]


lemma line_area (x y b : ℝ) :
    (∫ t in x..y, width y + b * (y - t)) =
      (y - x) * width y + b * (y - x)^2 / 2 := by
  have hL : Continuous (fun t : ℝ => b * (y - t)) := by fun_prop
  have hT : Continuous (fun t : ℝ => t) := continuous_id
  rw [integral_add (continuous_const.intervalIntegrable _ _) (hL.intervalIntegrable _ _),
    integral_const, integral_const_mul, integral_sub (continuous_const.intervalIntegrable _ _)
      (hT.intervalIntegrable _ _), integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

lemma chord_bound (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    (y - x) * width y + (width x - width y) * (y - x) / 2 ≤ area y - area x := by
  let m := (width x - width y) / (y - x)
  have hd := sub_pos.mpr hxy
  have hm : m * (y - x) = width x - width y := div_mul_cancel₀ _ hd.ne'
  have hm' : m * (width x + width y) = x + y := by
    apply mul_right_cancel₀ hd.ne'
    rw [mul_right_comm, hm]
    nlinarith [wsq (x := x) ⟨hx, hxy.le.trans hy⟩,
      wsq (x := y) ⟨hx.trans hxy.le, hy⟩]
  have hid : 2*m*width y + m^2 * (y-x) = x + y := by
    linear_combination hm' + m * hm
  have hL : Continuous (fun t : ℝ => width y + m * (y - t)) := by fun_prop
  rw [area_diff, ← hm]
  convert (integral_mono_on hxy.le (hL.intervalIntegrable (μ := volume) x y)
      (width_cont.intervalIntegrable x y) ?_) using 1
  · rw [line_area]
    ring
  intro t ht
  have he : width t ^ 2 - (width y + m*(y-t))^2 = (y-t)*(t-x)*(1+m^2) := by
    linear_combination wsq (x := t) ⟨hx.trans ht.1, ht.2.trans hy⟩ -
      wsq (x := y) ⟨hx.trans hxy.le, hy⟩ - (y-t) * hid
  have hnon := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1))
    (show (0:ℝ) ≤ 1 + m^2 by positivity)
  change width y + m * (y-t) ≤ width t
  nlinarith [wnn t]

lemma tangent_bound (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    area y - area x ≤ (y - x) * width y + (y / width y) * (y - x)^2 / 2 := by
  have hw := wpos (x := y) ⟨hx.trans hxy.le, hy⟩
  have hL : Continuous (fun t : ℝ => width y + (y / width y) * (y - t)) := by fun_prop
  rw [area_diff, ← line_area]
  apply integral_mono_on hxy.le (width_cont.intervalIntegrable _ _) (hL.intervalIntegrable _ _)
  intro t ht
  apply le_of_mul_le_mul_left _ hw
  change width y * width t ≤ width y * (width y + (y / width y) * (y - t))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hw.ne']
  nlinarith [wsq (x := t) ⟨hx.trans ht.1, ht.2.trans hy.le⟩,
    wsq (x := y) ⟨hx.trans hxy.le, hy.le⟩, sq_nonneg (width y - width t), sq_nonneg (y-t)]

/-- Isolate the scalar estimate used to control the accumulated error. -/
lemma ratio_bound {a b c d r : ℝ} (ha : 1 ≤ a) (ha5 : a ≤ 5)
    (hb : 0 ≤ b) (hb8 : b ≤ 8) (hc : c * a ^ 3 = b)
    (hd : 0 ≤ d) (hr : 2 * r = a^2 - 1 + b*d) (hrb : r ≤ b) :
    r ≤ Real.log a + 8*(b-c) + 4*d := by
  have hp : 0 < a := by linarith
  have hc0 : 0 ≤ c := by
    apply nonneg_of_mul_nonneg_left _ (pow_pos hp 3)
    rwa [hc]
  have hca : c ≤ b := by
    have hh : 1 ≤ a ^ 3 := one_le_pow₀ ha
    nlinarith
  have hb' : a - 1 ≤ b := by nlinarith [mul_nonneg hb hd, sq_nonneg (a-1)]
  have he : (a-1)^2 ≤ 5*(b-c) := by
    calc
      _ ≤ b*(a-1) := by nlinarith
      _ ≤ a*(b-c) := by
        have hac : a*c ≤ b := by
          have haa : a ≤ a^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a * (a + 1) by positivity)]
          nlinarith
        nlinarith
      _ ≤ _ := by nlinarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hi : a⁻¹ ≤ 1 - (a-1) + (a-1)^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_inv_cancel₀ hp.ne']
    nlinarith [pow_nonneg (sub_nonneg.mpr ha) 3]
  nlinarith [mul_le_mul_of_nonneg_right hb8 hd]

lemma step_area (hu : 0 < u) (hu1 : u ≤ 1) (hx : 0 ≤ x)
    (hs : IsLeast (roots u x) y) :
    u + (u/2) * (Real.log (width x) - Real.log (width y)) ≤ area y - area x ∧
    area y - area x ≤ u + (u/2) * (Real.log (width x) - Real.log (width y) +
      8 * (potential u y - potential u x) + 4*(y-x)) := by
  obtain ⟨hxy,hy,hsmall⟩ := step_bounds hu hu1 hx hs
  have hw := wpos (x := y) ⟨hx.trans hxy.le, hy⟩
  have hv := wpos (x := x) ⟨hx, hxy.trans hy⟩
  have he := hs.1.2
  let a := width x / width y
  have ha : 1 ≤ a := (one_le_div hw).2 (wmono hx hxy.le)
  have hl : Real.log a = Real.log (width x) - Real.log (width y) :=
    Real.log_div hv.ne' hw.ne'
  rw [← hl]
  constructor
  · have hh := Real.log_le_sub_one_of_pos (show 0 < a by linarith)
    apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u / 2)) u)
    apply le_trans _ (chord_bound hx hxy hy.le)
    apply le_of_eq
    dsimp [a]
    rw [← he]
    field_simp
  let r := y*(y-x) / width y ^ 2
  have hb : 0 ≤ potential u y := by unfold potential; positivity
  have hb8 : potential u y ≤ 8 := (div_le_iff₀ (pow_pos hw 3)).2 hsmall
  have hby : potential u y = (y-x) / width y ^ 2 := by
    unfold potential
    rw [← he]
    field_simp
  have hc : potential u x * a ^ 3 = potential u y := by
    dsimp [potential,a]
    field_simp
  have hr : 2*r = a^2 - 1 + potential u y * (y-x) := by
    rw [hby]
    dsimp [r,a]
    field_simp
    nlinarith only [wsq (x := x) ⟨hx, hxy.le.trans hy.le⟩,
      wsq (x := y) ⟨hx.trans hxy.le, hy.le⟩]
  have hrb : r ≤ potential u y := by
    rw [hby]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hxy.le)]
  have ha5 : a ≤ 5 := by
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hxy.le)]
  have hh := ratio_bound ha ha5 hb hb8 hc (sub_nonneg.mpr hxy.le) hr hrb
  apply le_trans (tangent_bound hx hxy hy)
  calc
    _ = u + (u/2) * r := by
      dsimp [r]
      rw [← he]
      field_simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ u / 2)) u

/-- Both bounds telescope. The potential is uniformly at most eight. -/
lemma history (hu : 0 < u) (hu1 : u ≤ 1) {k : ℕ} (h : reached u k y) :
    y ∈ Ico (0 : ℝ) 1 ∧ potential u y ≤ 8 ∧
    (k:ℝ)*u - (u/2) * Real.log (width y) ≤ area y ∧
    area y ≤ (k:ℝ)*u + (u/2) *
      (-Real.log (width y) + 8*potential u y + 4*y) := by
  induction k generalizing y with
  | zero =>
    rw [reached] at h
    subst y
    refine ⟨⟨le_rfl, zero_lt_one⟩, ?_, ?_, ?_⟩
    · simp [potential]
      linarith
    · simp [area]
    · simp [area, potential]
      <;> positivity
  | succ k ih =>
    rw [reached] at h
    obtain ⟨x, h, hs⟩ := h
    obtain ⟨hx, _, hlow, hhigh⟩ := ih h
    obtain ⟨hxy,hy,hsmall⟩ := step_bounds hu hu1 hx.1 hs
    have hw := wpos (x := y) ⟨hx.1.trans hxy.le, hy⟩
    obtain ⟨hl, hh⟩ := step_area hu hu1 hx.1 hs
    refine ⟨⟨hx.1.trans hxy.le, hy⟩, (div_le_iff₀ (pow_pos hw 3)).2 hsmall, ?_, ?_⟩
    · push_cast
      linarith only [hlow, hl]
    · push_cast
      linarith only [hhigh, hh]

lemma final_log {n : ℝ} (hn : 0 < n) (hy : y ∈ Ico (0 : ℝ) 1)
    (hu : n * u = π / 4) (h1 : potential u y ≤ 8) (h2 : width y ^ 3 ≤ 8 * u) :
    -32 ≤ Real.log n + 3 * Real.log (width y) ∧
    Real.log n + 3 * Real.log (width y) ≤ 8 := by
  have hw := wpos hy
  have h3 := (div_le_iff₀ (pow_pos hw 3)).1 h1
  let z := n * width y ^ 3
  have hz : 0 < z := by dsimp [z]; positivity
  have h4 : 1 ≤ 32*z := by
    dsimp [z]
    nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left h3 hn.le]
  have h5 : z ≤ 8 := by
    dsimp [z]
    nlinarith [Real.pi_lt_four, mul_le_mul_of_nonneg_left h2 hn.le]
  have h6 : z⁻¹ ≤ 32 := by
    apply le_of_mul_le_mul_right _ hz
    rwa [inv_mul_cancel₀ hz.ne']
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hl
  have hh := Real.log_le_sub_one_of_pos hz
  have he : Real.log z = Real.log n + 3 * Real.log (width y) := by
    dsimp [z]
    rw [Real.log_mul hn.ne' (pow_pos hw 3).ne', Real.log_pow]
    norm_num
  rw [← he]
  constructor <;> linarith

end SemicircleStack

open SemicircleStack

theorem OMA.solution : type_of% @OMA.S_mo_447970.main := by
  refine ⟨64, by norm_num, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  let u := π / (4 * (n:ℝ))
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : u ≤ 1 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_lt_four]
  have he : (n:ℝ)*u = π / 4 := by
    dsimp [u]
    field_simp
  have bound : lengths n ⊆ Iic n := by
    rintro k ⟨y, hy⟩
    obtain ⟨h,_,hl,_⟩ := history hu hu1 hy
    have hw : width y ≤ 1 := by simpa using wmono (x := 0) le_rfl h.1
    have hl' : Real.log (width y) ≤ 0 := Real.log_nonpos (wnn y) hw
    have harea := area_le h.2.le
    rw [total_area, ← he] at harea
    have hk : (k : ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ hu
      linarith only [hl, harea, mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ u / 2 by positivity) hl']
    change k ≤ n
    exact_mod_cast hk
  have hfin := (Set.finite_Iic n).subset bound
  refine ⟨hfin, ?_⟩
  have hne : (lengths n).Nonempty := ⟨0, 0, by simp [reached]⟩
  let m := sSup (lengths n)
  have hm : IsGreatest (lengths n) m := hne.isGreatest_csSup hfin
  have hmn : m ≤ n := bound hm.1
  obtain ⟨y, hy⟩ := hm.1
  obtain ⟨h, hp, hl, hh⟩ := history hu hu1 hy
  have hstop : ¬ (roots u y).Nonempty := by
    intro hroot
    obtain ⟨z, hz⟩ := root_least hroot
    have hnxt : m+1 ∈ lengths n := by
      refine ⟨z, ?_⟩
      rw [reached]
      exact ⟨y, hy, hz⟩
    exact (Nat.not_succ_le_self m) (hm.2 hnxt)
  have hw := last_bound hu ⟨h.1, h.2.le⟩ hstop
  obtain ⟨hloglo,hloghi⟩ := final_log hn0 h he hp hw
  have harea : area 1 = (n:ℝ)*u := total_area.trans he.symm
  have hlower : -Real.log (width y) / 2 ≤ (n:ℝ) - m := by
    apply le_of_mul_le_mul_right _ hu
    linarith only [hl, harea, area_le h.2.le]
  have hupper : (n:ℝ) - m ≤ -Real.log (width y) / 2 + 42 := by
    apply le_of_mul_le_mul_right _ hu
    have htail := tail_le (x := y) ⟨h.1, h.2.le⟩
    linarith only [harea, hh, hw, htail, mul_le_mul_of_nonneg_left hp hu.le,
      mul_le_mul_of_nonneg_left h.2.le hu.le]
  change |((n - m : ℕ) : ℝ) - Real.log n / 6| ≤ 64
  rw [Nat.cast_sub hmn, abs_le]
  constructor <;> linarith only [hlower,hupper,hloglo,hloghi]
