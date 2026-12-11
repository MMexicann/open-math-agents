import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

-- Step Transcendental.transcendental_gompertzConstant.R1.H1: hypothesis H1 of reduction Transcendental.transcendental_gompertzConstant.R1
-- Credit: @MMexicann
-- H1 := gompertzConstant = - ∫ (u : ℝ) in Set.Ioi 0, Real.exp (-u) / (u + 1)

-- Compare Real.eulerGompertzConstant_eq_integral in PaperLib, for the positive convention.
-- Here the pinned definition has a leading minus sign. Translate on the right by 1.
open MeasureTheory Set

theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H1 := by
  change -Real.exp 1 * (∫ t : ℝ in Ioi 1, Real.exp (-t) / t) =
    -∫ u : ℝ in Ioi 0, Real.exp (-u) / (u + 1)
  have hs := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_image_emb
    (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding
    (fun t : ℝ => Real.exp (-t) / t) (Ioi 0)
  rw [Set.image_add_const_Ioi, zero_add] at hs
  rw [hs, neg_mul, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [← mul_div_assoc, ← Real.exp_add, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
