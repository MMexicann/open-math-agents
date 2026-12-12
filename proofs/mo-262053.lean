import OMAStatements.S_mo_262053

/-!
The scalar logarithm series to the mth power gives the m independent summation
indices. Each integration variable contributes one copy of the reciprocal of
their sum plus one. For a uniform bound, distribute half of the first power of
this last denominator equally among the m coordinates.

To identify each total degree r coefficient A(m,r), weight the summands by
the sum of the shifted indices, r + m. This cancels one factor at a time.
Symmetry and deletion of that coordinate yield the cumulative recurrence.
Taking its first difference and multiplying by a factorial gives the unsigned
Stirling recurrence.
-/

open MeasureTheory Set OMA.S_mo_262053

noncomputable section

namespace LogProduct262053

lemma pairSeries {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (h : HasSum f a) (k : HasSum g b) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    HasSum (fun j : α × β => f j.1 * g j.2) (a*b) := by
  apply h.mul k
  exact Summable.mul_of_nonneg (f := f) (g := g) h.summable k.summable
    (fun i => hf i) (fun i => hg i)

lemma multiSeries {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (hp : ∀ i, 0 ≤ f i) (m : ℕ) :
    HasSum (fun j : Fin m → ℕ => ∏ i, f (j i)) (a ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (m+1) => ℕ)).hasSum_iff.mp
    have hh := pairSeries h ih hp (fun j => Finset.prod_nonneg (fun i _ => hp (j i)))
    simpa [Function.comp_def, Fin.prod_univ_succ] using hh

variable {m n : ℕ}

def total (j : Fin m → ℕ) : ℝ := (∑ i, (j i : ℝ)) + 1

def coeff (j : Fin m → ℕ) : ℝ := ∏ i, 1 / ((j i : ℝ)+1)

lemma total_ge (j : Fin m → ℕ) : 1 ≤ total j := by
  unfold total
  simp only [le_add_iff_nonneg_left]
  positivity

lemma coeff_ge (j : Fin m → ℕ) : 0 ≤ coeff j :=
  Finset.prod_nonneg (fun _ _ => by positivity)

lemma coord_le (j : Fin m → ℕ) (i : Fin m) : (j i : ℝ)+1 ≤ total j := by
  exact add_le_add_left (Finset.single_le_sum (f := fun i => (j i:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ _)) _


def expo (m : ℕ) : ℝ := 1/(2*(m:ℝ))

def major (j : Fin m → ℕ) : ℝ := ∏ i, 1 / ((j i : ℝ) + 1) ^ (1 + expo m)

lemma major_nonneg (j : Fin m → ℕ) : 0 ≤ major j :=
  Finset.prod_nonneg (fun _ _ => by positivity)

lemma major_summable (hm : 0 < m) : Summable (major (m := m)) := by
  let f (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1) ^ (1 + expo m)
  have he : 0 < expo m := by unfold expo; positivity
  have hf : Summable f := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + expo m by linarith))
    simpa [f] using h
  exact (multiSeries hf.hasSum (fun k => by unfold f; positivity) m).summable

lemma coeff_le (hm : 0 < m) (j : Fin m → ℕ) :
    coeff j ≤ major j * Real.sqrt (total j) := by
  have ht := total_ge j
  have tp : 0 < total j := by linarith
  have he : 0 ≤ expo m := by unfold expo; positivity
  have h (i) : 1 / ((j i:ℝ)+1) ≤
      (1 / ((j i:ℝ)+1) ^ (1 + expo m)) * (total j)^expo m := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hle := Real.rpow_le_rpow (by positivity) (coord_le j i) he
    field_simp
    exact hle
  have eq : Real.sqrt (total j) = ∏ _i : Fin m, (total j)^expo m := by
    rw [Real.sqrt_eq_rpow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast tp.le, show expo m * (m:ℝ) = 1/2 by unfold expo; field_simp]
  unfold coeff major
  rw [eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h i)

lemma ratio_mono (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.sqrt b / b^n ≤ Real.sqrt a / a^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hb : 0 < b := ha.trans_le hab
  have h (x : ℝ) (hx : 0 < x) : Real.sqrt x / x^(k+1) =
      1 / (Real.sqrt x * x^k) := by
    rw [pow_succ]
    field_simp
    exact Real.sq_sqrt hx.le
  rw [h _ ha, h _ hb]
  gcongr

lemma term_nonneg (j : Fin m → ℕ) : 0 ≤ term n j :=
  div_nonneg (coeff_ge _) (pow_nonneg (zero_le_one.trans (total_ge _)) _)

lemma term_upper (hm : 0 < m) (hn : 0 < n) (j : Fin m → ℕ) {a : ℝ}
    (ha : 0 < a) (hle : a ≤ total j) :
    term n j ≤ major j * (Real.sqrt a / a ^ n) := by
  have h := div_le_div_of_nonneg_right (coeff_le hm j)
    (pow_nonneg (zero_le_one.trans (total_ge j)) n)
  rw [mul_div_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (ratio_mono hn ha hle) (major_nonneg _))

lemma term_summable (hm : 0 < m) (hn : 0 < n) :
    Summable (fun j : Fin m → ℕ => term n j) := by
  apply Summable.of_nonneg_of_le (fun j => term_nonneg j) _ (major_summable hm)
  intro j
  simpa using term_upper hm hn j zero_lt_one (total_ge j)


def degree (j : Fin m → ℕ) := ∑ i, j i

def piece (j : Fin m → ℕ) (x : Fin n → ℝ) : ℝ :=
  coeff j * ∏ i, (x i)^(degree j)

lemma piece_integrable (j : Fin m → ℕ) : IntegrableOn (piece j) (cube n) := by
  let B : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)
  have hc : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hp : Continuous (piece (n := n) j) := by unfold piece; fun_prop
  exact (hp.continuousOn.integrableOn_compact hc).mono_set
    (fun x hx i _ => Ioo_subset_Icc_self (hx i (mem_univ _)))

lemma one_dim (k : ℕ) : (∫ x : ℝ in Ioo 0 1, x^k) = 1 / ((k:ℝ) + 1) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

lemma piece_integral (j : Fin m → ℕ) : (∫ x in cube n, piece j x) = term n j := by
  have em : (volume : Measure (Fin n → ℝ)).restrict (cube n) =
      Measure.pi (fun _ => volume.restrict (Ioo (0:ℝ) 1)) := by
    unfold cube
    rw [volume_pi, Measure.restrict_pi_pi]
  unfold piece
  rw [integral_const_mul, em, integral_fintype_prod_eq_pow (fun x : ℝ => x^(degree j)),
    Fintype.card_fin, one_dim, div_pow, one_pow, mul_one_div]
  simp [term,degree,coeff]

lemma cube_meas (n : ℕ) : MeasurableSet (cube n) :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)

lemma prod_pos_lt_one (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ cube n) :
    0 < ∏ i, x i ∧ (∏ i, x i) < 1 := by
  have h (i) : x i ∈ Ioo (0:ℝ) 1 := hx i (mem_univ _)
  refine ⟨Finset.prod_pos (fun i _ => (h i).1), ?_⟩
  let i : Fin n := ⟨0,hn⟩
  rw [← Finset.mul_prod_erase _ x (Finset.mem_univ i)]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (h i).1.le
    (Finset.prod_le_one₀ (fun i _ => (h i).1.le) (fun i _ => (h i).2.le))) (h i).2

lemma piece_sum (m : ℕ) (hn : 0 < n) {x : Fin n → ℝ} (hx : x ∈ cube n) :
    HasSum (fun j : Fin m → ℕ => piece j x) (integrand m x) := by
  let t := ∏ i, x i
  have h : 0 < t ∧ t < 1 := prod_pos_lt_one hn hx
  let f (k : ℕ) := 1 / ((k:ℝ)+1) * t^k
  have hf : HasSum f (-Real.log (1-t) / t) := by
    have e := (Real.hasSum_pow_div_log_of_abs_lt_one
      (show |t| < 1 by rw [abs_of_pos h.1]; exact h.2)).div_const t
    refine e.congr_fun (fun k => ?_)
    dsimp only [f]
    rw [pow_succ]
    have := h.1
    field_simp
  have hp (k) : 0 ≤ f k := by
    have := h.1
    unfold f
    positivity
  apply (multiSeries hf hp m).congr_fun
  intro j
  dsimp only [f, piece, coeff, degree, t]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]


lemma evaluation (hm : 0 < m) (hn : 0 < n) :
    HasSum (fun j : Fin m → ℕ => term n j) (∫ x in cube n, integrand m x) := by
  have eq (j : Fin m → ℕ) : (∫ x in cube n, ‖piece j x‖) = term n j := by
    refine Eq.trans ?_ (piece_integral (n := n) j)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (cube_meas n)] with x hx
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (coeff_ge _) (Finset.prod_nonneg (fun i _ =>
        pow_nonneg (hx i (mem_univ i)).1.le _))))
  have hs : Summable (fun j : Fin m → ℕ => ∫ x in cube n, ‖piece j x‖) := by
    simp_rw [eq]
    exact term_summable hm hn
  have he : (∫ x in cube n, ∑' j : Fin m → ℕ, piece j x) =
      ∫ x in cube n, integrand m x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (cube_meas n)] with x hx
    exact (piece_sum m hn hx).tsum_eq
  have h := hasSum_integral_of_summable_integral_norm
    (F := fun j : Fin m → ℕ => piece (n := n) j) (fun j => piece_integrable j) hs
  simpa only [piece_integral, he] using h

lemma not_box (N : ℕ) {j : Fin m → ℕ} (hj : j ∉ box m N) : (N:ℝ) + 1 ≤ total j := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_range] at hj
  obtain ⟨i,hi⟩ := not_forall.mp hj
  have he : (N:ℝ) ≤ (j i:ℝ) := by exact_mod_cast not_lt.mp hi
  exact (add_le_add_left he _).trans (coord_le j i)


lemma truncation (hm : 0 < m) (hn : 0 < n) (N : ℕ) :
    |(∫ x in cube n, integrand m x) - ∑ j ∈ box m N, term n j| ≤
      (∑' j : Fin m → ℕ, major j) * Real.sqrt ((N:ℝ)+1) / ((N:ℝ)+1)^n := by
  let q := Real.sqrt ((N:ℝ)+1) / ((N:ℝ)+1)^n
  have hq : 0 ≤ q := by unfold q; positivity
  let b := fun j : Fin m → ℕ => if j ∈ box m N then term n j else 0
  have hb : HasSum b (∑ j ∈ box m N, term n j) := by
    have e : (∑ j ∈ box m N, b j) = ∑ j ∈ box m N, term n j :=
      Finset.sum_congr rfl fun j hj => ite_eq_left hj
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero (fun j hj => ite_eq_right hj)
  have hlo (j : Fin m → ℕ) : b j ≤ term n j := by
    unfold b
    split
    · exact le_rfl
    · exact term_nonneg _
  have hhi (j : Fin m → ℕ) : term n j ≤ b j + major j * q := by
    by_cases hj : j ∈ box m N
    · exact (ite_eq_left hj : b j = term n j).symm.le.trans
        (le_add_of_nonneg_right (mul_nonneg (major_nonneg _) hq))
    · rw [show b j = 0 from ite_eq_right hj, zero_add]
      exact term_upper hm hn j (by positivity) (not_box _ hj)
  have h := evaluation hm hn
  rw [abs_of_nonneg (sub_nonneg.mpr (hasSum_le hlo hb h)), mul_div_assoc]
  have e := hasSum_le hhi h (hb.add ((major_summable hm).hasSum.mul_right q))
  exact sub_le_iff_le_add'.mpr e

lemma int_nonzero (hm : 0 < m) (hn : 0 < n) :
    (∫ x in cube n, integrand m x) ≠ 0 := by
  rw [← (evaluation hm hn).tsum_eq]
  exact ((term_summable hm hn).tsum_pos (fun j => term_nonneg _) (fun _ => 0)
    (by simp [term])).ne'



def layer (m r : ℕ) := (box m (r+1)).filter (fun j => degree j = r)

def below (m r : ℕ) := (box m (r+1)).filter (fun j => degree j ≤ r)

def A (m r : ℕ) := ∑ j ∈ layer m r, coeff j

lemma mem_cover {j : Fin m → ℕ} {r : ℕ} (hj : degree j ≤ r) : j ∈ box m (r+1) := by
  refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_)
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans hj)

@[simp] lemma mem_layer {j : Fin m → ℕ} {r : ℕ} :
    j ∈ layer m r ↔ degree j = r := by
  rw [layer, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_cover h.le, h⟩⟩

@[simp] lemma mem_below {j : Fin m → ℕ} {r : ℕ} :
    j ∈ below m r ↔ degree j ≤ r := by
  rw [below, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_cover h, h⟩⟩

lemma symmetry (r : ℕ) (i : Fin (m+1)) :
    (∑ j ∈ layer (m+1) r, ((j i:ℝ)+1) * coeff j) =
    ∑ j ∈ layer (m+1) r, ((j 0:ℝ)+1) * coeff j := by
  let e := Equiv.swap i 0
  have swap (j : Fin (m+1) → ℕ) : (j ∘ e) ∘ e = j := by
    ext k
    simp [e]
  have mem (j : Fin (m+1) → ℕ) (hj : j ∈ layer (m+1) r) :
      j ∘ e ∈ layer (m+1) r := by
    exact mem_layer.mpr ((Equiv.sum_comp e j).trans (mem_layer.mp hj))
  refine Finset.sum_bij (fun j _ => j ∘ e) mem ?_ ?_ ?_
  · intro j _ k _ h
    exact (swap j).symm.trans ((congrArg (fun x => x ∘ e) h).trans (swap k))
  · exact fun j hj => ⟨j ∘ e, mem j hj, swap j⟩
  · intro j _
    have c : coeff (j ∘ e) = coeff j := Equiv.prod_comp e fun k => 1 / ((j k:ℝ) + 1)
    rw [c]
    simp [e]

lemma first_coordinate (m r : ℕ) :
    (∑ j ∈ layer (m+1) r, ((j 0:ℝ)+1) * coeff j) = ∑ j ∈ below m r, coeff j := by
  have split (j : Fin (m+1) → ℕ) : degree j = j 0 + degree (Fin.tail j) :=
    Fin.sum_univ_succ j
  refine Finset.sum_bij (fun j _ => Fin.tail j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_layer, split] at hj
    rw [mem_below]
    omega
  · intro j hj k hk h
    rw [mem_layer, split] at hj hk
    have e : j 0 = k 0 := by rw [h] at hj; omega
    rw [← Fin.cons_self_tail j, e, h, Fin.cons_self_tail]
  · intro j hj
    rw [mem_below] at hj
    refine ⟨Fin.cons (r-degree j) j, ?_, ?_⟩
    · rw [mem_layer, split, Fin.cons_zero, Fin.tail_cons]
      omega
    · exact Fin.tail_cons _ _
  · intro j _
    unfold coeff
    rw [Fin.prod_univ_succ, ← mul_assoc, mul_one_div, div_self (by positivity), one_mul]
    rfl


lemma sum_below (m r : ℕ) :
    (∑ j ∈ below m r, coeff j) = ∑ s ∈ Finset.range (r+1), A m s := by
  have he (j) (hj : j ∈ below m r) : degree j ∈ Finset.range (r+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_below.mp hj))
  rw [← Finset.sum_fiberwise_of_maps_to he]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have es : (below m r).filter (fun j => degree j = s) = layer m s := by
    ext j
    rw [Finset.mem_filter, mem_below, mem_layer]
    exact ⟨And.right, fun h => ⟨h.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hs)), h⟩⟩
  rw [es]
  rfl

lemma recurrence (m r : ℕ) :
    ((r:ℝ)+(m:ℝ)+1) * A (m+1) r =
      ((m:ℝ)+1) * ∑ s ∈ Finset.range (r+1), A m s := by
  have e (j) (hj : j ∈ layer (m+1) r) :
      (r:ℝ)+(m:ℝ)+1 = ∑ i, ((j i:ℝ)+1) := by
    have h : (∑ i, (j i:ℝ)) = r := by exact_mod_cast (mem_layer.mp hj)
    rw [Finset.sum_add_distrib, h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    push_cast
    ring
  calc
    _ = ∑ j ∈ layer (m+1) r, ∑ i, ((j i:ℝ)+1) * coeff j := by
      unfold A
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [e j hj, Finset.sum_mul]
    _ = ∑ _ : Fin (m+1), ∑ j ∈ below m r, coeff j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => (symmetry r i).trans (first_coordinate m r)
    _ = _ := by
      simp [sum_below, nsmul_eq_mul]


lemma A_zero (m : ℕ) : A m 0 = 1 := by
  let z : Fin m → ℕ := fun _ => 0
  have he : layer m 0 = {z} := by
    ext j
    rw [mem_layer, Finset.mem_singleton]
    constructor
    · intro hj
      funext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans hj.le)
    · rintro rfl
      simp [degree,z]
  simp [A, he, z, coeff]

lemma stirling_coeff (m r : ℕ) :
    (↑(r+m).factorial : ℝ) * A m r =
      (m.factorial:ℝ) * ↑(Nat.stirlingFirst (r+m) m) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => simp [A_zero]
    | succ r =>
      have he : layer 0 (r+1) = ∅ := by
        ext j
        simp [degree]
      simp [A,he]
  | succ m ih =>
    induction r with
    | zero => simp [A_zero, Nat.stirlingFirst_self]
    | succ r h =>
      have e := recurrence m (r+1)
      rw [Finset.sum_range_succ, mul_add, ← recurrence m r] at e
      have u : (↑(r+1):ℝ)+(m:ℝ)+1 = ↑(r+m+1+1) := by push_cast; ring
      rw [u] at e
      rw [show r.succ + m.succ = r + m + 1 + 1 by omega, Nat.factorial_succ (r+m+1),
        Nat.stirlingFirst_succ_succ, Nat.factorial_succ m]
      push_cast
      rw [show r + m.succ = r + m + 1 by omega, Nat.factorial_succ m] at h
      push_cast at h
      have ih' := ih (r+1)
      rw [show r+1+m = r+m+1 by omega] at ih'
      push_cast at e
      linear_combination
        (↑(r+m+1).factorial : ℝ) * e +
        ((r:ℝ)+(m:ℝ)+1) * h + ((m:ℝ)+1) * ih'

lemma stirling_sum (hm : 0 < m) (hn : 0 < n) :
    HasSum (fun r : ℕ => (m.factorial:ℝ) * ↑(Nat.stirlingFirst (r+m) m) /
        ((↑(r+m).factorial:ℝ) * ((r:ℝ)+1)^n)) (∫ x in cube n, integrand m x) := by
  apply ((evaluation hm hn).tsum_fiberwise degree).congr_fun
  intro r
  have he : (degree (m := m) ⁻¹' ({r} : Set ℕ)) = (layer m r : Set (Fin m → ℕ)) := by
    ext j
    simp
  rw [he, Finset.tsum_subtype', ← stirling_coeff, mul_div_mul_left _ _ (by positivity)]
  unfold A
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : (∑ i, (j i:ℝ)) = r := by exact_mod_cast (mem_layer.mp hj)
  rw [term, h]
  rfl

end LogProduct262053

end

open LogProduct262053 in
theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro m hm
  refine ⟨∑' j : Fin m → ℕ, major j, ?_, ?_⟩
  · exact (major_summable hm).tsum_pos (fun j => major_nonneg j) (fun _ => 0)
      (by simp [major])
  intro n hn
  refine ⟨?_, evaluation hm hn, stirling_sum hm hn, truncation hm hn⟩
  by_contra h
  exact int_nonzero hm hn (integral_undef h)

