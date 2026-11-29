import OMAStatements.S_oeis_a024459
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

-- Original Lean proof by @eliayousf.

open PowerSeries OMA.S_oeis_a024459
open scoped PowerSeries

private lemma partial_succ (n m : ℕ) :
    weightedSum n (m + 1) = weightedSum n m + fibonacci (m + 1) * lucas (n - m) := by
  simp only [weightedSum, Finset.sum_range_succ]

private lemma partial_recur (n m : ℕ) (hm : m ≤ n + 1) :
    weightedSum (n + 2) m = weightedSum (n + 1) m + weightedSum n m := by
  unfold weightedSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show n + 2 - k = (n - k) + 2 by omega, lucas,
    show n + 1 - k = (n - k) + 1 by omega, mul_add]

private def d (n : ℕ) : ℤ := a (n + 2) - a (n + 1) - a n

private lemma d_val (n : ℕ) :
    d n = fibonacci ((n + 1) / 2 + 1) * lucas ((n + 1) / 2 + n % 2) := by
  let m := (n + 1) / 2
  unfold d a
  rw [show (n + 2 + 1) / 2 = m + 1 by omega, partial_succ, partial_recur n m (by omega)]
  by_cases h : n % 2 = 0
  · rw [show (n + 1 + 1) / 2 = m + 1 by omega, partial_succ,
      show n + 2 - m = m + 2 by omega, show n + 1 - m = m + 1 by omega, lucas, h]
    dsimp only [m]
    ring_nf
  · rw [show (n + 1 + 1) / 2 = m by omega, show n + 2 - m = m + 1 by omega,
      show n % 2 = 1 by omega]
    ring

private lemma product_recur (p q : ℕ) :
    fibonacci (p + 3) * lucas (q + 3) =
      2 * (fibonacci (p + 2) * lucas (q + 2)) +
      2 * (fibonacci (p + 1) * lucas (q + 1)) - fibonacci p * lucas q := by
  simp only [fibonacci, lucas]
  ring

private lemma d_recur (n : ℕ) : d (n + 6) = 2 * d (n + 4) + 2 * d (n + 2) - d n := by
  have shift (j : ℕ) : d (n + 2 * j) =
      fibonacci ((n + 1) / 2 + 1 + j) * lucas ((n + 1) / 2 + n % 2 + j) := by
    rw [d_val, show (n + 2 * j + 1) / 2 = (n + 1) / 2 + j by omega,
      show (n + 2 * j) % 2 = n % 2 by omega]
    congr 2 <;> omega
  have h := product_recur ((n + 1) / 2 + 1) ((n + 1) / 2 + n % 2)
  rw [← shift 3, ← shift 2, ← shift 1, ← d_val n] at h
  simpa using h

private noncomputable def residual : ℤ⟦X⟧ := (1 - X ^ 1 - X ^ 2) * mk a

private lemma coeff_residual (n : ℕ) :
    coeff n residual =
      a n - (if 1 ≤ n then a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0) := by
  simp only [residual, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk]

private lemma coeff_shift (n : ℕ) : coeff (n + 2) residual = d n := by
  simp (disch := omega) only [coeff_residual, ite_eq_left,
    show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, d]

theorem OMA.solution : type_of% @OMA.S_oeis_a024459.main := by
  rw [show ((1 + X ^ 2 : ℤ⟦X⟧) * (1 + X - X ^ 2) * (1 - X - X ^ 2) ^ 2) =
      (1 - C 2 * X ^ 2 - C 2 * X ^ 4 + X ^ 6) * (1 - X ^ 1 - X ^ 2) by simp; ring,
    mul_assoc]
  change _ * residual = _
  ext n
  simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_X, coeff_X_pow]
  by_cases hn : n < 8
  · interval_cases n <;> norm_num [coeff_residual, a, weightedSum, lucas, fibonacci, Finset.sum_range_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp (disch := omega) only [ite_eq_left, ite_eq_right, mul_zero, add_zero, sub_zero,
      show k + 8 - 2 = k + 4 + 2 by omega, show k + 8 - 4 = k + 2 + 2 by omega,
      show k + 8 - 6 = k + 2 by omega, show k + 8 = k + 6 + 2 by omega, coeff_shift]
    rw [d_recur]
    ring
