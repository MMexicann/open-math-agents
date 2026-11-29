import OMAStatements.S_oeis_a289260
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Original Lean proof by @eliayousf.

open PowerSeries OMA.S_oeis_a289260
open scoped PowerSeries

-- N is the numerator, K the recurrence polynomial, and H the first-difference series.
private noncomputable def N : ℤ⟦X⟧ := 1 + X ^ 1 + X ^ 5 + X ^ 6
private noncomputable def K : ℤ⟦X⟧ := 1 - X ^ 1 - X ^ 3 - X ^ 3
private noncomputable def H : ℤ⟦X⟧ := (1 - X ^ 1) * generatingSeries

private lemma cancel_floor (n : ℕ) :
    signedFloor (n + 6) + signedFloor (n + 5) + signedFloor (n + 1) + signedFloor n = 0 := by
  have shift (k : ℕ) : 8 * (k + 5 + 1) / 5 = 8 * (k + 1) / 5 + 8 := by omega
  rw [show n + 6 = n + 1 + 5 by omega]
  simp only [signedFloor, shift, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private lemma denominator_mul : N * denominator = (1 - X ^ 1) * K := by
  rw [show (1 - X ^ 1) * K =
    (1 : ℤ⟦X⟧) - X ^ 1 - X ^ 1 + X ^ 2 - X ^ 3 - X ^ 3 + X ^ 4 + X ^ 4 by unfold K; ring]
  ext n
  simp only [N, denominator, add_mul, one_mul, map_add, map_sub,
    coeff_X_pow_mul', coeff_mk, coeff_one, coeff_X_pow]
  by_cases h : n < 6
  · interval_cases n <;> norm_num [signedFloor]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simpa (disch := omega) only [ite_eq_left, ite_eq_right, Nat.add_sub_cancel, add_zero, sub_zero, zero_add,
      show k + 6 - 1 = k + 5 by omega, show k + 6 - 5 = k + 1 by omega] using cancel_floor k

theorem OMA.solution : type_of% @OMA.S_oeis_a289260.main := by
  have inv : denominator * generatingSeries = 1 := by
    unfold generatingSeries
    apply mul_invOfUnit
    norm_num [denominator, signedFloor]
  have prod : K * H = N := calc
    K * H = ((1 - X ^ 1) * K) * generatingSeries := by unfold H; ring
    _ = N := by rw [← denominator_mul, mul_assoc, inv, mul_one]
  have nonneg_coeff (n : ℕ) : 0 ≤ coeff n N := by
    simp only [N, map_add, coeff_one, coeff_X_pow]
    split_ifs <;> norm_num
  have pos_coeff (n : ℕ) : 0 < coeff n H := by
    induction n using Nat.strongRecOn
    rename_i n ih
    have eq := congrArg (coeff n) prod
    simp only [K, sub_mul, one_mul, map_sub, coeff_X_pow_mul'] at eq
    cases n with
    | zero =>
      simp [N] at eq ⊢
      omega
    | succ n =>
      have prev := ih n (by omega)
      have hnum := nonneg_coeff (n + 1)
      by_cases h : 3 ≤ n + 1
      · have := ih (n - 2) (by omega)
        simp [h] at eq
        omega
      · simp [h] at eq
        omega
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [H, a, sub_mul, one_mul, map_sub, coeff_X_pow_mul',
    ite_eq_left (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, sub_pos] using pos_coeff (n + 1)

