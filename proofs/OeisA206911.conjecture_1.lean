import FormalConjectures.OEIS.«206911»
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Padé bound for the exponential keeps the harmonic exponential
    below 2*n+1 and bounds each successive increment by two. -/

open Real OeisA206911

private noncomputable def E (n : ℕ) : ℝ := exp (harmonic n : ℝ)

private theorem E_succ (n : ℕ) : E (n + 1) = E n * exp ((n : ℝ) + 1)⁻¹ := by
  simp [E, harmonic_succ, exp_add]

private theorem E_hiStep (n : ℕ) (h : E n ≤ 2 * n + 1) : E (n + 1) ≤ E n + 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hx : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : 0 < 2 - ((n : ℝ) + 1)⁻¹ := by linarith
  rw [E_succ]
  refine (mul_le_mul_of_nonneg_left
    (exp_le_two_add_div_two_sub (by positivity) (by linarith : ((n : ℝ) + 1)⁻¹ < 2))
    (show 0 ≤ E n from exp_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hd]
  field_simp
  nlinarith

private theorem E_hi (n : ℕ) : E n ≤ 2 * n + 1 := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
      push_cast
      linarith [E_hiStep n ih]

private theorem E_lo (n : ℕ) : (n : ℝ) + 1 ≤ E n := by
  simpa [E, exp_log (by positivity : (0 : ℝ) < n + 1)]
    using exp_le_exp.mpr (log_add_one_le_harmonic n)

private theorem E_loStep (n : ℕ) : E n + 1 ≤ E (n + 1) := by
  have h : 1 ≤ E n * ((n : ℝ) + 1)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact E_lo n
  rw [E_succ]
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp ((n : ℝ) + 1)⁻¹)
    (show 0 ≤ E n from exp_nonneg _)
  linarith

private theorem harmonicFloorStep (n : ℕ) :
    ⌊E n - 1⌋ + 1 ≤ ⌊E (n + 1) - 1⌋ ∧ ⌊E (n + 1) - 1⌋ ≤ ⌊E n - 1⌋ + 2 := by
  constructor
  · rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by push_cast; linarith [E_loStep n])
  · rw [← Int.floor_add_intCast]
    exact Int.floor_mono (by push_cast; linarith [E_hiStep n (E_hi n)])

theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n _
  obtain ⟨hfl, hfu⟩ := harmonicFloorStep n
  have fnn (k : ℕ) : 0 ≤ ⌊E k - 1⌋ :=
    Int.floor_nonneg.mpr (by linarith [E_lo k, Nat.cast_nonneg (α := ℝ) k])
  dsimp only [E] at hfl hfu fnn
  unfold diff a
  push_cast
  rw [Int.toNat_of_nonneg (fnn (n + 1)), Int.toNat_of_nonneg (fnn n)]
  omega
