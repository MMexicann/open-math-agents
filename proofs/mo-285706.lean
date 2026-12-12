import OMAStatements.S_mo_285706

-- Problem: Concavification of Orlicz function
-- Credit: @MMexicann

/-!
The unit ball on a sequence space never tests values of the Orlicz
function beyond the first level one. We keep the Euclidean unit ball
exactly and change the growth at infinity. This addresses the global
half-line in the question, without changing the basis constants.
-/

open Filter OMA.S_mo_285706

namespace Orlicz285706

noncomputable def exampleM (t : ℝ) : ℝ := max (t^2) (t^4)

lemma isOrlicz : Orlicz exampleM := by
  refine ⟨?_, ?_, by norm_num [exampleM], ?_, ?_⟩
  · intro t
    simp [exampleM, (show Even (4:ℕ) by decide).neg_pow]
  · have h₂ : ConvexOn ℝ Set.univ (fun t : ℝ => t^2) :=
      (show Even (2:ℕ) by decide).convexOn_pow
    have h₄ : ConvexOn ℝ Set.univ (fun t : ℝ => t^4) :=
      (show Even (4:ℕ) by decide).convexOn_pow
    exact h₂.sup h₄
  · exact fun t => le_trans (sq_nonneg t) (le_max_left _ _)
  · exact tendsto_atTop_mono (f := fun t : ℝ => t^2)
      (fun t => le_max_left _ _) (tendsto_pow_atTop (by decide))

lemma unitBall {d : ℕ} (x : Fin d → ℝ) (r : ℝ) (hr : 0 < r) :
    (∑ i, exampleM (|x i| / r)) ≤ 1 ↔ Real.sqrt (∑ i, x i ^ 2) ≤ r := by
  have eq : ∑ i, (|x i|/r)^2 = (∑ i, x i^2)/r^2 := by
    simp only [div_pow, sq_abs, Finset.sum_div]
  rw [Real.sqrt_le_left hr.le, ← div_le_one (by positivity : 0 < r^2), ← eq]
  constructor
  · intro h
    exact le_trans (Finset.sum_le_sum (fun i _ => le_max_left _ _)) h
  · intro h
    refine le_trans (Finset.sum_le_sum ?_) h
    intro i hi
    have ht : (|x i|/r)^2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j => (|x j|/r)^2)
        (fun j _ => sq_nonneg _) hi).trans h
    unfold exampleM
    apply max_le le_rfl
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (sq_nonneg (|x i| / r))

lemma lux_eq {d : ℕ} (x : Fin d → ℝ) :
    lux exampleM x = Real.sqrt (∑ i, x i ^ 2) := by
  let R := Real.sqrt (∑ i, x i ^ 2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have mem : ∀ t : ℝ, R < t → t ∈ {r : ℝ | 0 < r ∧ ∑ i, exampleM (|x i| / r) ≤ 1} :=
    fun t ht => ⟨hR.trans_lt ht, (unitBall x t (hR.trans_lt ht)).mpr ht.le⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact ⟨R+1, mem _ (by linarith)⟩
  · exact fun t ht => (unitBall x t ht.1).mp ht.2
  · intro w hw
    obtain ⟨t, hrt, htw⟩ := exists_between hw
    exact ⟨t, mem t hrt, htw⟩

lemma oneConvex : BasisConvex exampleM 1 := by
  refine ⟨1, one_pos, ?_⟩
  intro n d x
  simp only [Real.rpow_one, div_one, one_mul, lux_eq]
  let z : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun j => |x i j|)
  have ht := norm_sum_le Finset.univ z
  have hcoord (j : Fin d) : (∑ i, z i) j = ∑ i, |x i j| :=
    map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) j) z Finset.univ
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, hcoord] at ht
  simpa only [z, WithLp.ofLp_toLp, sq_abs] using ht

lemma twoConcave : BasisConcaveTwo exampleM := by
  refine ⟨1, one_pos, ?_⟩
  intro n d x
  simp only [one_mul, lux_eq, sq_abs, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact le_of_eq (congrArg Real.sqrt (Finset.sum_comm))

lemma noConcave (g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Ici 0) g)
    (h : Comparable (fun t => exampleM (Real.sqrt t)) g) : False := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := h
  have h0 : 0 ≤ g 0 := by simpa [exampleM] using (hcomp 0 le_rfl).1
  have h1 : g 1 ≤ C := by simpa [exampleM] using (hcomp 1 zero_le_one).2
  let t := C / c + 1
  have ht : 1 < t := by unfold t; exact lt_add_of_pos_left 1 (div_pos hC hc)
  have hp := zero_lt_one.trans ht
  have hlo : c * t^2 ≤ g t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) (hcomp t hp.le).1
    unfold exampleM
    exact le_trans (by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hp.le]) (le_max_right _ _)
  have hconv := @hg.2 t (show t ∈ Set.Ici (0:ℝ) from hp.le)
    0 (show (0:ℝ) ∈ Set.Ici 0 from (le_refl (0:ℝ))) (1/t) (1-1/t)
    (by positivity) (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using ht.le))) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, one_div, inv_mul_cancel₀ hp.ne'] at hconv
  have hs : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ ht.le)
  have hi : g t / t ≤ C := by
    rw [div_eq_inv_mul]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hs h0)) (hconv.trans h1)
  have hct : C < c*t := by
    unfold t
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  have hu := (div_le_iff₀ hp).mp hi
  linarith only [hu, hlo, mul_lt_mul_of_pos_right hct hp]

end Orlicz285706

open Orlicz285706

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285706.main) := by
  intro claim
  obtain ⟨g, hg, he⟩ := ((claim exampleM 1 isOrlicz le_rfl (by norm_num)).mp
    ⟨oneConvex, twoConcave⟩).2
  exact noConcave g hg he
