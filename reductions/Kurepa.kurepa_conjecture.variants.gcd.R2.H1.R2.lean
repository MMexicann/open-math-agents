import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @MMexicann
-- For p = 2m+1 let F(X) = sum of j! X^j for 0 <= j < p. The product
-- F(X) F(-X) is C(X^2), where over the prime field
-- C(T) = T^(p-1) + sum of (2j+1)!/(j+1) T^j for 0 <= j < m.
-- The two questions below concern multiplicity and sign at T = 1.
-- This filter alone is insufficient: p = 5, 13, 37 all pass it.

open Finset Kurepa

namespace OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2

-- A root at 1 is simple: C(1) + C'(1) is the sum of the odd factorials.
def H1 : Prop :=
  ∀ r : ℕ, (4*r+1).Prime →
    (4*r+1) ∣ 1 + ∑ j ∈ range (2*r), (2*j+1).factorial / (j+1) →
    ¬ (4*r+1) ∣ ∑ j ∈ range (2*r), (2*j+1).factorial

-- Identify the sign of a root by testing the alternating factorial instead.
def H2 : Prop :=
  ∀ r : ℕ, (4*r+1).Prime →
    (4*r+1) ∣ 1 + ∑ j ∈ range (2*r), (2*j+1).factorial / (j+1) →
    (4*r+1) ∣ 1 + ∑ j ∈ range (2*r), (2*j+1) * (2*j+1).factorial

-- The convolution is evaluated over the integers before reducing modulo p.
lemma telescope (n : ℕ) :
    ((n : ℤ) + 2) * (∑ i ∈ range (n+1),
      (-1 : ℤ)^i * i.factorial * (n-i).factorial) =
    (1 + (-1 : ℤ)^n) * (n+1).factorial := by
  let f (i : ℕ) : ℤ := (-1)^i * i.factorial * (n+1-i).factorial
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range (n+1), (f i - f (i+1)) := by
      refine sum_congr rfl ?_
      intro i hi
      have hi' := mem_range.mp hi
      have hn : (↑(n-i) : ℤ) + (i : ℤ) = n := by
        exact_mod_cast (show n - i + i = n by omega)
      dsimp only [f]
      rw [show n+1-(i+1) = n-i by omega, show n+1-i = n-i+1 by omega,
        Nat.factorial_succ (n-i), Nat.factorial_succ i, pow_succ]
      push_cast
      linear_combination - ((-1:ℤ)^i * i.factorial * (n-i).factorial) * hn
    _ = _ := by
      rw [sum_range_sub']
      dsimp only [f]
      rw [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, pow_succ]
      push_cast
      ring

lemma even_coeff (j : ℕ) :
    (∑ i ∈ range (2*j+1), (-1:ℤ)^i * i.factorial * (2*j-i).factorial) =
      (((2*j+1).factorial / (j+1) : ℕ) : ℤ) := by
  have h := telescope (2*j)
  have ht := congrArg (fun x : ℕ => (x:ℤ)) (Nat.mul_div_cancel'
    (Nat.dvd_factorial (Nat.succ_pos j) (show j+1 ≤ 2*j+1 by omega)))
  rw [pow_mul, neg_one_sq, one_pow] at h
  push_cast at h
  simp only [Nat.cast_mul, Nat.cast_succ] at ht
  apply mul_left_cancel₀ (show (2*((j:ℤ)+1)) ≠ 0 by positivity)
  linear_combination h - 2*ht

lemma odd_coeff (j : ℕ) :
    (∑ i ∈ range (2*j+1+1), (-1:ℤ)^i * i.factorial * (2*j+1-i).factorial) = 0 := by
  have h := telescope (2*j+1)
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, add_neg_cancel, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

lemma group_pairs {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ j ∈ range (2*n), f j) = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma row {p : ℕ} (x : ZMod p) (n : ℕ) :
    (∑ i ∈ range (n+1), ((-x)^i * i.factorial) * (x^(n-i) * (n-i).factorial)) =
    x^n * ((∑ i ∈ range (n+1),
      (-1:ℤ)^i * i.factorial * (n-i).factorial : ℤ) : ZMod p) := by
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have he : x^i * x^(n-i) = x^n := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [he.symm, ← neg_one_mul x, mul_pow]
  push_cast
  ring

lemma truncate {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) {n : ℕ} (hn : p ≤ n) :
    (∑ i ∈ range n, x^i * i.factorial) = ∑ i ∈ range p, x^i * i.factorial := by
  symm
  apply sum_subset (range_mono hn)
  intro j hj nj
  have fj : (j.factorial : ZMod p) = 0 := by
    rw [CharP.cast_eq_zero_iff, hp.out.dvd_factorial]
    exact Nat.not_lt.mp (mt mem_range.mpr nj)
  rw [fj, mul_zero]

lemma triangle {p : ℕ} [hp : Fact p.Prime] (x : ZMod p) :
    (∑ i ∈ range p, (-x)^i * i.factorial) * (∑ i ∈ range p, x^i * i.factorial) =
      ∑ n ∈ range (2*(p-1)+1), ∑ i ∈ range (n+1),
        ((-x)^i * i.factorial) * (x^(n-i) * (n-i).factorial) := by
  have hp0 := hp.out.pos
  have hk : p ≤ 2*(p-1)+1 := by omega
  rw [← truncate (-x) hk, sum_mul]
  rw [sum_range_diag_flip _ (fun i j => ((-x)^i * i.factorial) * (x^j * j.factorial))]
  refine sum_congr rfl ?_
  intro i hi
  rw [← mul_sum]
  by_cases hs : i < p
  · rw [truncate x (show p ≤ 2*(p-1)+1-i by omega)]
  · have fi : (i.factorial : ZMod p) = 0 := by
      rw [CharP.cast_eq_zero_iff, hp.out.dvd_factorial]
      omega
    rw [fi, mul_zero, zero_mul, zero_mul]

-- The highest coefficient is the square of the Wilson residue.
lemma top_row {p m : ℕ} [hp : Fact p.Prime] (e : 2*m+1 = p) (x : ZMod p) :
    (∑ i ∈ range (2*(p-1)+1),
      ((-x)^i * i.factorial) * (x^(2*(p-1)-i) * (2*(p-1)-i).factorial)) =
    x^(2*(p-1)) := by
  rw [row, Int.cast_sum, sum_eq_single (p-1)]
  · rw [show 2*(p-1)-(p-1) = p-1 by omega]
    push_cast
    have hs : (-1:ZMod p)^(p-1) = 1 := by
      rw [show p-1 = 2*m by omega, pow_mul, neg_one_sq, one_pow]
    rw [hs, ZMod.wilsons_lemma]
    ring
  · intro j hj ne
    push_cast
    by_cases h : p ≤ j
    · have h0 := (CharP.cast_eq_zero_iff (ZMod p) p j.factorial).mpr
        (hp.out.dvd_factorial.mpr h)
      rw [h0, mul_zero, zero_mul]
    · have h0 := (CharP.cast_eq_zero_iff (ZMod p) p (2*(p-1)-j).factorial).mpr
        (hp.out.dvd_factorial.mpr (by omega))
      rw [h0, mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

lemma product_formula {p m : ℕ} [hp : Fact p.Prime] (e : 2*m+1 = p) (x : ZMod p) :
    (∑ i ∈ range p, (-x)^i * i.factorial) * (∑ i ∈ range p, x^i * i.factorial) =
      x^(2*(p-1)) +
        ∑ j ∈ range m, x^(2*j) * (((2*j+1).factorial / (j+1) : ℕ) : ZMod p) := by
  rw [triangle, sum_range_succ, top_row e, add_comm, group_pairs]
  simp only [row, even_coeff, odd_coeff, Int.cast_natCast, Int.cast_zero, mul_zero, add_zero]
  congr 1
  symm
  apply sum_subset (range_mono (by omega : m ≤ p - 1))
  intro j hj nj
  have hj' := mem_range.mp hj
  have mj : m ≤ j := Nat.not_lt.mp (mt mem_range.mpr nj)
  have no : ¬ p ∣ j+1 := by
    intro hd
    have := Nat.le_of_dvd (Nat.succ_pos j) hd
    omega
  have z : (((2*j+1).factorial / (j+1) : ℕ) : ZMod p) = 0 := by
    rw [CharP.cast_eq_zero_iff]
    apply (hp.out.dvd_mul.mp _).resolve_left no
    rw [Nat.mul_div_cancel' (Nat.dvd_factorial (Nat.succ_pos j) (show j+1 ≤ 2*j+1 by omega))]
    exact hp.out.dvd_factorial.mpr (by omega)
  rw [z, mul_zero]

lemma pair_formula (m : ℕ) :
    left_factorial (2*m+1) =
      (1 + ∑ j ∈ range m, (2*j+1) * (2*j+1).factorial) +
      2 * ∑ j ∈ range m, (2*j+1).factorial := by
  rw [left_factorial, sum_range_succ', group_pairs, Nat.factorial_zero,
    add_comm, add_assoc, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  rw [Nat.factorial_succ (2*j+1)]
  ring

lemma alternating_sum (p m : ℕ) :
    (∑ i ∈ range (2*m+1), (-(1:ZMod p))^i * i.factorial) =
      ((1 + ∑ j ∈ range m, (2*j+1) * (2*j+1).factorial : ℕ) : ZMod p) := by
  rw [sum_range_succ', group_pairs, add_comm, pow_zero, Nat.factorial_zero,
    Nat.cast_add, Nat.cast_one, Nat.cast_sum, one_mul]
  congr 1
  refine sum_congr rfl ?_
  intro j hj
  rw [pow_succ _ (2*j+1), pow_succ _ (2*j), pow_mul, neg_one_sq, one_pow,
    Nat.factorial_succ (2*j+1)]
  push_cast
  ring

-- A zero of the shorter product test detects exactly the two possible signs.
lemma product_test {p m : ℕ} [hp : Fact p.Prime] (e : 2*m+1 = p) :
    p ∣ 1 + ∑ j ∈ range m, (2*j+1).factorial / (j+1) ↔
      p ∣ 1 + ∑ j ∈ range m, (2*j+1) * (2*j+1).factorial ∨ p ∣ left_factorial p := by
  have av := alternating_sum p m
  rw [e] at av
  have plain : (∑ i ∈ range p, (1:ZMod p)^i * i.factorial) = (left_factorial p : ZMod p) := by
    simp [left_factorial]
  have h := product_formula e (1:ZMod p)
  rw [av, plain] at h
  simp only [← CharP.cast_eq_zero_iff (ZMod p) p, ← mul_eq_zero]
  rw [h]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one, one_pow, one_mul]

-- Neither hypothesis imposes an extra restriction beyond the original claim.
lemma converse (parent : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1) :
    H1 ∧ H2 := by
  have step : ∀ r : ℕ, (4*r+1).Prime →
      (4*r+1) ∣ 1 + ∑ j ∈ range (2*r), (2*j+1).factorial / (j+1) →
      (¬ (4*r+1) ∣ ∑ j ∈ range (2*r), (2*j+1).factorial) ∧
      (4*r+1) ∣ 1 + ∑ j ∈ range (2*r), (2*j+1) * (2*j+1).factorial := by
    intro r hp test
    have pp : Fact (4*r+1).Prime := ⟨hp⟩
    have e : 2*(2*r)+1 = 4*r+1 := by omega
    have no : ¬ (4*r+1) ∣ left_factorial (4*r+1) :=
      fun h => parent r hp ((OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.midpoint_collision_iff
        (4*r+1) (2*r) (by omega)).mpr h)
    have alt := ((product_test e).mp test).resolve_right no
    refine ⟨?_, alt⟩
    intro odd
    apply no
    have h := pair_formula (2*r)
    rw [e] at h
    rw [h]
    exact Nat.dvd_add alt (dvd_mul_of_dvd_right odd _)
  exact ⟨fun r hp t => (step r hp t).1, fun r hp t => (step r hp t).2⟩

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1 := by
  intro simple sign r hp collision
  let p := 4*r+1
  let m := 2*r
  have pp : Fact p.Prime := ⟨hp⟩
  have e : 2*m+1 = p := by dsimp [p,m]; omega
  have bad : p ∣ left_factorial p :=
    (OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.midpoint_collision_iff
      p m (by omega)).mp collision
  have test := (product_test e).mpr (Or.inr bad)
  have paired : left_factorial p =
      (1 + ∑ j ∈ range m, (2*j+1) * (2*j+1).factorial) +
      2 * ∑ j ∈ range m, (2*j+1).factorial := by
    rw [← e, pair_formula]
  rw [paired] at bad
  have d2 : p ∣ 2 * ∑ j ∈ range m, (2*j+1).factorial :=
    (Nat.dvd_add_iff_right (sign r hp test)).mpr bad
  have big := pp.out.two_le
  have no : ¬ p ∣ 2 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    dsimp [p] at this big
    omega
  exact simple r hp test ((pp.out.dvd_mul.mp d2).resolve_left no)

end OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2
