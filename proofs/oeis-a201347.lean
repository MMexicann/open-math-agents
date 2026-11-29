import OMAStatements.S_oeis_a201347
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Credit for the original proof: @jleguina.

namespace OMA.S_oeis_a201347

open PowerSeries

private abbrev Row := Fin 2 × Fin 2

private def step (r : Row) (t s0 s1 : Bool) (w : Row) : Bool :=
  decide (r.1 < w.1 ∨ (r.1 = w.1 ∧ r.2 ≤ w.2)) && (t || decide (w.1 ≤ w.2)) &&
    (s0 || decide (w.1 = r.1)) && (s1 || decide (w.2 = r.2))

private def N (r : Row) (t s0 s1 : Bool) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Row, if ok r t s0 s1 (List.ofFn y) = true then 1 else 0

private lemma sum_cons (m : ℕ) (f : List Row → ℕ) :
    ∑ x : Fin (m + 1) → Row, f (List.ofFn x) =
      ∑ c : Row, ∑ y : Fin m → Row, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

private lemma N_succ (r : Row) (t s0 s1 : Bool) (m : ℕ) :
    N r t s0 s1 (m + 1) = ∑ w : Row, if step r t s0 s1 w = true then
      N w (t || decide (w.1 < w.2)) (decide (w.1 = w.2) || decide (w.1 = r.1))
        (decide (w.2 = w.1) || decide (w.2 = r.2)) m else 0 := by
  unfold N
  rw [sum_cons m (fun l => if ok r t s0 s1 l = true then 1 else 0)]
  apply Finset.sum_congr rfl
  intro w _
  change (∑ y : Fin m → Row, if (step r t s0 s1 w && ok w _ _ _ (List.ofFn y)) = true
    then 1 else 0) = _
  by_cases h : step r t s0 s1 w = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

/-- Suffix counts along the four successive blocks. Only the states reached by
a valid first row are needed. -/
private lemma counts (m : ℕ) :
    (∀ t, N (1,1) t true true m = 1) ∧
    N (1,0) true true true m = m + 1 ∧
    N (1,0) true false false m = m ∧
    N (0,1) true true true m = 1 + (m+1).choose 2 ∧
    N (0,1) true false false m = (if m = 0 then 0 else 1 + m.choose 2) ∧
    N (0,1) true true false m = (if m = 0 then 0 else 2 + m.choose 2) ∧
    N (0,0) false true true m = (if m = 0 then 1 else m.choose 3 + 3*m - 1) := by
  induction m with
  | zero => simp [N, ok]
  | succ m ih =>
    obtain ⟨h11,h10,h10new,h01,_,h01left,h00⟩ := ih
    refine ⟨fun t => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [N_succ, step, Fintype.sum_prod_type, Fin.sum_univ_two, h11, h10, h10new,
      h01, h01left, h00, Nat.choose_succ_succ, Nat.choose_one_right]
    all_goals try omega
    split_ifs <;> simp_all
    omega

private lemma a_succ (m : ℕ) :
    a (m+1) = N (0,0) false true true m + N (0,1) true false false m + N (1,1) false true true m := by
  unfold a
  rw [Finset.card_filter, sum_cons m (fun l => if valid l = true then 1 else 0)]
  simp [valid, Fintype.sum_prod_type, Fin.sum_univ_two, N, add_assoc]

private lemma a_two (n : ℕ) : a (n+2) = (n+2).choose 3 + 3*n + 4 := by
  change a (n + 1 + 1) = _
  rw [a_succ]
  obtain ⟨h1,_,_,_,h5,_,h7⟩ := counts (n+1)
  simp only [h1,h5,h7, Nat.add_one_ne_zero, ite_false, Nat.choose_succ_succ']
  omega


private noncomputable def binomial (d : ℕ) : ℚ⟦X⟧ :=
  mk fun n => ((d+n).choose d : ℚ)

private lemma gf_mul :
    gf * (1 - X) ^ 4 = X * (2 - 4 * X + 4 * X ^ 2 - 2 * X ^ 3 + X ^ 4) := by
  have hseries : gf = X + X^1 * binomial 0 + C 3 * (X^2 * binomial 1) + X^3 * binomial 3 := by
    ext n
    simp only [gf, coeff_mk, map_add, coeff_X, coeff_X_pow_mul', coeff_C_mul,
      binomial, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, zero_add]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num [show a 1 = 2 by decide, a_two 0]
    · have hf := a_two (n-2)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hf
      simp (disch := omega) [ite_eq_left, ite_eq_right, hf, show 3 + (n - 3) = n by omega,
        Nat.cast_sub (show 2 ≤ n by omega)]
      ring
  have hb (d : ℕ) : binomial d * (1-X)^(d+1) = 1 :=
    mk_add_choose_mul_one_sub_pow_eq_one ℚ d
  rw [hseries]
  simp only [map_ofNat]
  linear_combination X * (1 - X) ^ 3 * hb 0 +
    3 * X ^ 2 * (1 - X) ^ 2 * hb 1 + X ^ 3 * hb 3

private lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hc (m : ℕ) : (a (m+2) : ℤ) = ((m+2).choose 3 : ℤ) + 3*m + 4 := by
    exact_mod_cast a_two m
  change (a ((m+1+1+1+1)+2) : ℤ) = 4*a ((m+1+1+1)+2) - 6*a ((m+1+1)+2) +
    4*a ((m+1)+2) - a (m+2)
  simp only [hc]
  change (((m+2+1+1+1+1).choose 3 : ℕ) : ℤ) + _ + _ = _
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_add, Nat.cast_one]
  ring

end OMA.S_oeis_a201347

open OMA.S_oeis_a201347 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a201347.main :=
  ⟨(eq_mul_inv_iff_mul_eq (by simp)).2 gf_mul, recurrence⟩

