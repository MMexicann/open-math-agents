import OMAStatements.S_mo_481899

-- Problem: Representation of Dirac-delta distribution in subspace of functions
-- Source: https://mathoverflow.net/questions/481899
-- Credit: @MMexicann
-- The question's comments suggest localization. Desk note #1461297 by
-- @pankajarm describes varying a single ridge. Here one infinite sequence
-- with distinct directions works simultaneously at every truncation.

open MeasureTheory Set OMA.S_mo_481899

namespace Ridge481899

noncomputable section

def a (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)
def r (i : ℕ) : ℝ := (a i)^3
def b (i : ℕ) : ℝ := Real.sqrt (1 - (a i)^2)
def u (i : ℕ) : Plane := (-a i, -b i)
def t (i : ℕ) : ℝ := a i * r i
def φ (i : ℕ) : Plane → ℝ := ridge (u i) (t i)

lemma apos (i : ℕ) : 0 < a i := by unfold a; positivity
lemma ale (i : ℕ) : a i ≤ 1 := by
  unfold a
  rw [div_le_iff₀ (by positivity), one_mul]
  simp

lemma adec : StrictAnti a := by
  intro i j h
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left (by exact_mod_cast h) 1)

lemma rpos (i : ℕ) : 0 < r i := pow_pos (apos i) 3
lemma rle (i : ℕ) : r i ≤ 1 := pow_le_one₀ (apos i).le (ale i)

lemma rdec : StrictAnti r := by
  intro i j h
  exact pow_lt_pow_left₀ (adec h) (apos j).le (by decide)

lemma tpos (i : ℕ) : 0 < t i := mul_pos (apos i) (rpos i)

lemma tdec : StrictAnti t := by
  intro i j h
  exact mul_lt_mul_of_pos_left (rdec h) (apos j) |>.trans
    (mul_lt_mul_of_pos_right (adec h) (rpos i))

lemma unit (i : ℕ) : (u i).1 ^ 2 + (u i).2 ^ 2 = 1 := by
  have hp := sub_nonneg.mpr (pow_le_one₀ (apos i).le (ale i) (n := 2))
  simp only [u, neg_sq, b, Real.sq_sqrt hp, add_sub_cancel]

lemma at_zero (i : ℕ) : φ i (0,0) = t i := by
  simp [φ, ridge, max_eq_left (tpos i).le]

lemma φcont (i : ℕ) : Continuous (φ i) := by
  unfold φ ridge
  fun_prop

lemma compact : IsCompact square := isCompact_Icc.prod isCompact_Icc

lemma integr {f : Plane → ℝ} (h : Continuous f) : IntegrableOn f square :=
  h.continuousOn.integrableOn_compact compact

lemma ccont {n : ℕ} (c : Fin n → ℝ) : Continuous (combination φ c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (φcont _)

lemma supported {z : Plane} (hz : z ∈ square) (i : ℕ) (h : r i ≤ z.1) :
    φ i z = 0 := by
  apply max_eq_right
  change -a i * z.1 + -b i * z.2 + a i * r i ≤ 0
  have hb : 0 ≤ b i := Real.sqrt_nonneg _
  linarith only [mul_nonneg hb hz.2.1, mul_le_mul_of_nonneg_left h (apos i).le]

lemma square_reg : square ⊆ closure (interior square) := by
  have hi : Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 ⊆ interior square :=
    interior_maximal (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      (isOpen_Ioo.prod isOpen_Ioo)
  have hc := closure_mono hi
  rwa [closure_prod_eq, closure_Ioo zero_ne_one] at hc

lemma indep (n : ℕ) : IndependentL2 φ n := by
  intro c hc
  have hs := (ccont c).pow 2
  have he : (fun z => combination φ c z ^ 2) =ᵐ[volume.restrict square] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integr hs)).mp hc
  have hall := Measure.eqOn_of_ae_eq he hs.continuousOn continuous_const.continuousOn square_reg
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hne : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := s.min' hne
  have hi : c i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
  let z : Plane := (r (i.val+1), 0)
  have hz : z ∈ square := ⟨⟨(rpos _).le, rle _⟩, le_rfl, zero_le_one⟩
  have hp : 0 < φ i.val z := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    change 0 < -a i.val * r (i.val+1) + -b i.val * 0 + a i.val * r i.val
    linarith only [mul_lt_mul_of_pos_left (rdec (Nat.lt_succ_self i.val)) (apos i.val)]
  have heq : combination φ c z = c i * φ i.val z := by
    unfold combination
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
    intro k _ hki
    by_cases hk : c k = 0
    · rw [hk, zero_mul]
    have hm : i ≤ k := Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hlt : i.val < k.val := show i < k from lt_of_le_of_ne hm (Ne.symm hki)
    rw [supported hz k.val (rdec.antitone hlt), mul_zero]
  have hez : (combination φ c z)^2 = 0 := hall hz
  rw [heq] at hez
  exact (pow_ne_zero 2 (mul_ne_zero hi hp.ne')) hez

-- The normal equations, with existence proved from the L² independence.
def gram (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun c i := ∫ z in square, φ i.val z * combination φ c z
  map_add' c d := by
    funext i
    simp only [Pi.add_apply, combination, add_mul, Finset.sum_add_distrib, mul_add]
    exact integral_add (integr ((φcont _).mul (ccont c))) (integr ((φcont _).mul (ccont d)))
  map_smul' k c := by
    funext i
    change (∫ z in square, φ i.val z * combination φ (k • c) z) =
      k * ∫ z in square, φ i.val z * combination φ c z
    have eq (z : Plane) : combination φ (k • c) z = k * combination φ c z := by
      simp only [combination, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    simp_rw [eq, mul_left_comm (φ i.val _) k]
    exact integral_const_mul _ _

lemma gram_energy {n : ℕ} (c : Fin n → ℝ) :
    (∫ z in square, (combination φ c z)^2) = ∑ i, c i * gram n c i := by
  let F (i : Fin n) (z : Plane) := c i * (φ i.val z * combination φ c z)
  have he (z : Plane) : (combination φ c z)^2 = ∑ i, F i z := by
    rw [sq]
    unfold F
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    rfl
  have hi : ∀ i ∈ Finset.univ, IntegrableOn (F i) square :=
    fun i _ => integr (continuous_const.mul ((φcont _).mul (ccont c)))
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

lemma representer (n : ℕ) : ∃ w, Represents φ n w := by
  have hinj : Function.Injective (gram n) := by
    intro c d h
    apply sub_eq_zero.mp
    apply indep n
    rw [gram_energy, map_sub, h, sub_self]
    simp
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun i : Fin n => φ i.val (0,0))
  exact ⟨combination φ c, ⟨c, rfl⟩, fun i => congrFun hc i⟩

lemma mass (i : ℕ) : (∫ z in square, φ i z ^ 2) ≤ (t i)^2 * r i := by
  let strip : Set Plane := Icc 0 (r i) ×ˢ Icc 0 1
  have hmeas : MeasurableSet strip := measurableSet_Icc.prod measurableSet_Icc
  have hsub : strip ⊆ square := Set.prod_mono (Icc_subset_Icc le_rfl (rle i)) (Subset.refl _)
  have hzero : (∫ z in square, φ i z ^ 2) = ∫ z in strip, φ i z ^ 2 := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod measurableSet_Icc) hsub ?_
    rintro z ⟨hz, hn⟩
    have hlt : r i < z.1 := lt_of_not_ge (fun hle => hn ⟨⟨hz.1.1, hle⟩, hz.2⟩)
    simp [supported hz i hlt.le]
  rw [hzero]
  have hcompact : IsCompact strip := isCompact_Icc.prod isCompact_Icc
  have hm : (∫ z in strip, φ i z ^ 2) ≤ ∫ _ in strip, t i ^ 2 := by
    refine setIntegral_mono_on (((φcont i).pow 2).continuousOn.integrableOn_compact hcompact)
      (continuous_const.continuousOn.integrableOn_compact hcompact) hmeas ?_
    intro z hz
    apply pow_le_pow_left₀ (le_max_right _ _)
    apply max_le _ (tpos i).le
    change -a i * z.1 + -b i * z.2 + t i ≤ t i
    have hb : 0 ≤ b i := Real.sqrt_nonneg _
    linarith only [mul_nonneg hb hz.2.1, mul_nonneg (apos i).le hz.1.1]
  refine hm.trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  simp [ENNReal.toReal_ofReal (rpos i).le]

-- Complete a square using the final feature. This avoids any estimate
-- of the inverse matrix or any dependence on its condition number.
lemma growth (n : ℕ) {w : Plane → ℝ} (h : Represents φ (n+1) w) :
    ((n:ℝ)+1)^3 ≤ ∫ z in square, (w z)^2 := by
  obtain ⟨⟨c, rfl⟩, heval⟩ := h
  let v := combination φ c
  have hv : Continuous v := ccont c
  have he : (∫ z in square, φ n z * v z) = t n := (heval (Fin.last n)).trans (at_zero n)
  let A := ((n:ℝ)+1)^3 / t n
  have hA : A * t n = ((n:ℝ)+1)^3 := div_mul_cancel₀ _ (tpos n).ne'
  have hAr : A^2 * (t n^2 * r n) = ((n:ℝ)+1)^3 := by
    rw [← mul_assoc, ← mul_pow, hA]
    unfold r a
    field_simp
  have hi : 0 ≤ ∫ z in square, (v z - A * φ n z)^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have heq (z : Plane) : (v z - A * φ n z)^2 =
      (v z ^ 2 + A^2 * (φ n z)^2) - 2*A * (φ n z * v z) := by ring
  have h₁ : IntegrableOn (fun z => v z ^ 2) square := integr (hv.pow 2)
  have h₂ : IntegrableOn (fun z => A^2 * (φ n z)^2) square :=
    integr (continuous_const.mul ((φcont n).pow 2))
  have h₃ : IntegrableOn (fun z => 2*A * (φ n z * v z)) square :=
    integr (continuous_const.mul ((φcont n).mul hv))
  simp_rw [heq] at hi
  have h₁₂ : IntegrableOn (fun z => v z ^ 2 + A^2 * (φ n z)^2) square := h₁.add h₂
  rw [integral_sub h₁₂ h₃, integral_add h₁ h₂, integral_const_mul,
    integral_const_mul, he] at hi
  have hm := mul_le_mul_of_nonneg_left (mass n) (sq_nonneg A)
  rw [hAr] at hm
  change ((n:ℝ)+1)^3 ≤ ∫ z in square, v z ^ 2
  linarith only [hi, hm, hA]

end
end Ridge481899

open Ridge481899

theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  choose w hw using fun n => representer (n+1)
  have hu : Function.Injective u := by
    intro i j h
    apply adec.injective
    exact neg_injective (congrArg Prod.fst h)
  refine ⟨u, t, w, unit, hu, tdec.injective, ?_, ?_, ?_⟩
  · intro i
    exact ⟨φcont i, fun _ => le_max_right _ _, integr ((φcont i).pow 2)⟩
  · exact fun n => ⟨indep _, hw n, growth n (hw n)⟩
  · rintro ⟨C,hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h : ((n:ℝ)+1)^2 ≤ C := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < n+1 by positivity)
      rw [← pow_succ]
      exact (growth n (hw n)).trans (hC n)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
