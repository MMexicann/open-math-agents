import OMAStatements.S_mo_144257

/-!
# An explicit second-moment and tail estimate

Source: https://mathoverflow.net/questions/144257
Credit: @mmexicann

Write d = |x-y|. Split d^p as (2R)^(p-2) d² plus a remainder.
The positive part of the remainder increases with d and
d ≤ 2 max(|x|,|y|), so one marginal excess pays for the whole remainder.
The martingale test φ(x) = 2x evaluates the integrated quadratic term.
-/

noncomputable section
open MeasureTheory OMA.S_mo_144257
open scoped ENNReal

namespace OMA.P_mo_144257

lemma split_power {p d : ℝ} (hp : 2 ≤ p) (hd : 0 ≤ d) :
    d ^ p = d ^ 2 * d ^ (p - 2) := by
  rcases hd.eq_or_lt with h | h
  · subst d
    rw [Real.zero_rpow (by linarith : p ≠ 0)]
    simp
  calc
    d ^ p = d ^ (((2 : ℕ) : ℝ) + (p - 2)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Real.rpow_add h, Real.rpow_natCast]

lemma excess_nonneg (p R x : ℝ) : 0 ≤ excess p R x :=
  mul_nonneg (sq_nonneg _) (le_max_right _ _)

lemma one_side {p d : ℝ} (hp : 2 ≤ p) (hd : 0 ≤ d) (R x : ℝ) (hx : d ≤ 2 * |x|) :
    d ^ p ≤ (2 * R) ^ (p - 2) * d ^ 2 + excess p R x := by
  rw [split_power hp hd, ← sub_le_iff_le_add']
  rw [mul_comm ((2 * R) ^ (p - 2)), ← mul_sub]
  have hpow := Real.rpow_le_rpow hd hx (sub_nonneg.mpr hp)
  calc
    _ ≤ d ^ 2 * max ((2 * |x|) ^ (p - 2) - (2 * R) ^ (p - 2)) 0 :=
      mul_le_mul_of_nonneg_left ((sub_le_sub hpow le_rfl).trans (le_max_left _ _))
        (sq_nonneg d)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hx 2) (le_max_right _ _)

lemma pointwise {p : ℝ} (hp : 2 ≤ p) (R x y : ℝ) :
    |x - y| ^ p ≤ (2 * R) ^ (p - 2) * (squareMoment y - squareMoment x - 2 * x * (y - x)) +
      excess p R x + excess p R y := by
  rw [show squareMoment y - squareMoment x - 2 * x * (y - x) = |x - y| ^ 2 by
    rw [sq_abs]
    unfold squareMoment
    ring]
  rcases le_total |x| |y| with h | h
  · have hb := one_side hp (abs_nonneg (x - y)) R y (by linarith [abs_sub x y])
    linarith only [hb, excess_nonneg p R x]
  · have hb := one_side hp (abs_nonneg (x - y)) R x (by linarith [abs_sub x y])
    exact hb.trans (le_add_of_nonneg_right (excess_nonneg p R y))

lemma test_integrable {P : Measure (ℝ × ℝ)}
    (hx : Integrable (fun z : ℝ × ℝ ↦ squareMoment z.1) P)
    (hy : Integrable (fun z : ℝ × ℝ ↦ squareMoment z.2) P) :
    Integrable (fun z : ℝ × ℝ ↦ 2 * z.1 * (z.2 - z.1)) P := by
  apply ((hx.const_mul (3 : ℝ)).add hy).mono'
  · exact ((measurable_fst.const_mul _).mul
      (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_le]
    change -(3 * z.1 ^ 2 + z.2 ^ 2) ≤ _ ∧ _ ≤ 3 * z.1 ^ 2 + z.2 ^ 2
    constructor
    · nlinarith [sq_nonneg (z.1 + z.2)]
    · nlinarith [sq_nonneg (z.1 - z.2), sq_nonneg z.1]

end OMA.P_mo_144257

open OMA.P_mo_144257

theorem OMA.solution : type_of% @OMA.S_mo_144257.main := by
  intro μ ν _ _ _ _ p hp R _
  refine iSup_le fun P ↦ iSup_le fun hP ↦ ?_
  rcases hP with ⟨_, _, rfl, rfl, hmart⟩
  unfold bound
  split_ifs with hm
  · rcases hm with ⟨hx, hy, hx', hy'⟩
    have X : Integrable (fun z : ℝ × ℝ ↦ squareMoment z.1) P := hx.comp_measurable measurable_fst
    have Y : Integrable (fun z : ℝ × ℝ ↦ squareMoment z.2) P := hy.comp_measurable measurable_snd
    have Tx : Integrable (fun z : ℝ × ℝ ↦ excess p R z.1) P :=
      hx'.comp_measurable measurable_fst
    have Ty : Integrable (fun z : ℝ × ℝ ↦ excess p R z.2) P :=
      hy'.comp_measurable measurable_snd
    have D := test_integrable X Y
    have hzero := hmart (fun x ↦ 2 * x) (measurable_id.const_mul _) D
    let a := (2 * R) ^ (p - 2)
    let B := fun z : ℝ × ℝ ↦ a * (squareMoment z.2 - squareMoment z.1 - 2 * z.1 * (z.2 - z.1)) +
      excess p R z.1 + excess p R z.2
    have gap : Integrable (fun z : ℝ × ℝ ↦ squareMoment z.2 - squareMoment z.1) P :=
      Y.sub X
    have weighed : Integrable (fun z : ℝ × ℝ ↦
        a * (squareMoment z.2 - squareMoment z.1 - 2 * z.1 * (z.2 - z.1))) P :=
      (gap.sub D).const_mul a
    have leftPart : Integrable (fun z : ℝ × ℝ ↦
        a * (squareMoment z.2 - squareMoment z.1 - 2 * z.1 * (z.2 - z.1)) +
        excess p R z.1) P := weighed.add Tx
    have hB : Integrable B P := leftPart.add Ty
    have hpos : 0 ≤ᵐ[P] B := Filter.Eventually.of_forall fun z ↦
      (Real.rpow_nonneg (abs_nonneg (z.1 - z.2)) p).trans (pointwise hp R z.1 z.2)
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal (B z) ∂P := lintegral_mono fun z ↦
        ENNReal.ofReal_le_ofReal (pointwise hp R z.1 z.2)
      _ = ENNReal.ofReal (∫ z, B z ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hB hpos).symm
      _ = _ := by
        dsimp only [B]
        rw [integral_add leftPart Ty, integral_add weighed Tx,
          integral_const_mul, integral_sub gap D, integral_sub Y X,
          hzero, sub_zero, integral_map measurable_fst.aemeasurable hx.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable hy.aestronglyMeasurable,
          integral_map measurable_fst.aemeasurable hx'.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable hy'.aestronglyMeasurable]
  · exact le_top

end
