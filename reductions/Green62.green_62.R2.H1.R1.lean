import OMAReductions.R_Green62_green_62_R2
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Totient
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @MMexicann
/-!
We count ordered prime-power pairs with a prescribed product modulo p.
The principal character contributes the square of the number of prime powers.
A central binomial coefficient gives a sufficient lower bound for this term.

For odd primes the first estimate controls bias between squares and nonsquares.
The second controls the shortfall within each of those two classes. It is
important to retain the complex square and the sign of the twisted sum here.
-/
namespace OMA.R_Green62_green_62_R2_H1_R1

open Filter Finset
open scoped Classical

/-- Bound the nonprincipal quadratic contribution independently of the twist. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    let A := (range p).filter IsPrimePow
    let C := (univ : Finset (DirichletCharacter ℂ p)).erase 1
    4 * (∑ χ ∈ C.filter (fun χ => χ ^ 2 = 1),
      ‖∑ a ∈ A, χ (a : ZMod p)‖ ^ 2) ≤ (A.card : ℝ) ^ 2

/-- One-sided cancellation in the higher-order characters, uniform in the twist. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let A := (range p).filter IsPrimePow
    let C := (univ : Finset (DirichletCharacter ℂ p)).erase 1;
    -((A.card : ℝ) ^ 2) ≤ 4 *
      (∑ χ ∈ C.filter (fun χ => χ ^ 2 ≠ 1),
        χ ((x : ZMod p)⁻¹) * (∑ a ∈ A, χ (a : ZMod p)) ^ 2).re

-- Each prime contributes at most 2n to the central binomial coefficient.
-- Taking n = p / 3 keeps every factor strictly below p.
lemma power_count_lower (p : ℕ) (hp : 12 ≤ p) :
    p ≤ 8 * Nat.log 2 p * ((range p).filter IsPrimePow).card := by
  let n := p / 3
  let S := (range (2 * n + 1)).filter IsPrimePow
  let f := fun q : ℕ => q ^ n.centralBinom.factorization q
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hnp : 2 * n < p := by dsimp [n]; omega
  have hsize : p ≤ 4 * n := by dsimp [n]; omega
  have hprod : S.prod f = n.centralBinom := by
    calc
      S.prod f = (range (2 * n + 1)).prod f := by
        refine Finset.prod_filter_of_ne ?_
        intro q _ hq
        by_contra h
        have hq' : ¬ q.Prime := fun hpr => h hpr.isPrimePow
        exact hq (by simp [Nat.factorization_eq_zero_of_not_prime _ hq'])
      _ = n.centralBinom := Nat.prod_pow_factorization_centralBinom n
  have hlow : 2 ^ n ≤ n.centralBinom := by
    have h : 2 ^ n * 2 ^ n ≤ 2 ^ n * n.centralBinom := by
      calc
        2 ^ n * 2 ^ n = 4 ^ n := (mul_pow (2 : ℕ) 2 n).symm
        _ ≤ n * n.centralBinom := (Nat.four_pow_lt_mul_centralBinom n hn).le
        _ ≤ 2 ^ n * n.centralBinom := Nat.mul_le_mul_right _ n.lt_two_pow_self.le
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos Nat.two_pos)
  have hlog : n ≤ (Nat.log 2 p + 1) * S.card := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    calc
      2 ^ n ≤ n.centralBinom := hlow
      _ = S.prod f := hprod.symm
      _ ≤ (2 * n) ^ S.card := by
        refine Finset.prod_le_pow_card S f (2 * n) ?_
        intro q _
        exact Nat.pow_factorization_choose_le (p := q) (k := n) (n := 2 * n) (by omega)
      _ ≤ (2 ^ (Nat.log 2 p + 1)) ^ S.card :=
        Nat.pow_le_pow_left (hnp.trans (Nat.lt_pow_succ_log_self Nat.one_lt_two p)).le _
      _ = 2 ^ ((Nat.log 2 p + 1) * S.card) := (pow_mul _ _ _).symm
  have hsub : S ⊆ (range p).filter IsPrimePow := by
    intro q hq
    obtain ⟨hr, hq'⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hr) hnp), hq'⟩
  have hpos : 0 < Nat.log 2 p := Nat.log_pos Nat.one_lt_two (by omega)
  calc
    p ≤ 4 * n := hsize
    _ ≤ 4 * ((Nat.log 2 p + 1) * S.card) := Nat.mul_le_mul_left 4 hlog
    _ = (4 * (Nat.log 2 p + 1)) * S.card := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul (by omega) (Finset.card_le_card hsub)

-- After k = 64, the sixth power grows by less than a factor of two per step.
lemma log_growth_bound (k : ℕ) (hk : 64 ≤ k) :
    262144 * k ^ 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h := Nat.pow_le_pow_left (show 10 * (k + 1) ≤ 11 * k by omega) 6
    rw [mul_pow, mul_pow] at h
    norm_num at h
    rw [pow_succ 2 k]
    omega

lemma power_density :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      2 * p.totient * (2 * (p.sqrt * Nat.log 2 p)) <
        ((range p).filter IsPrimePow).card ^ 2 := by
  filter_upwards [eventually_ge_atTop (12 : ℕ), eventually_ge_atTop (2 ^ 64 : ℕ)] with p hp hb
  intro hprime
  let k := Nat.log 2 p
  let A := (range p).filter IsPrimePow
  have hk : 64 ≤ k := Nat.le_log_of_pow_le Nat.one_lt_two hb
  have hs : 512 * k ^ 3 ≤ p.sqrt := by
    apply Nat.le_sqrt'.mpr
    calc
      (512 * k ^ 3) ^ 2 = 262144 * k ^ 6 := by ring
      _ ≤ 2 ^ k := log_growth_bound k hk
      _ ≤ p := Nat.pow_log_le_self 2 hprime.ne_zero
  have hkp : 0 < k ^ 3 := Nat.pow_pos (by omega)
  have hsmall : 256 * k ^ 3 < p.sqrt := by omega
  have hmid : 256 * k ^ 3 * p.sqrt < p :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsmall (Nat.sqrt_pos.mpr hprime.pos))
      (Nat.sqrt_le p)
  refine Nat.lt_of_mul_lt_mul_left (a := (8 * k) ^ 2) ?_
  calc
    (8 * k) ^ 2 * (2 * p.totient * (2 * (p.sqrt * k))) =
        p.totient * (256 * k ^ 3 * p.sqrt) := by ring
    _ ≤ p * (256 * k ^ 3 * p.sqrt) := Nat.mul_le_mul_right _ (Nat.totient_le p)
    _ < p * p := Nat.mul_lt_mul_of_pos_left hmid hprime.pos
    _ = p ^ 2 := (sq p).symm
    _ ≤ (8 * k * A.card) ^ 2 := Nat.pow_le_pow_left (power_count_lower p hp) 2
    _ = (8 * k) ^ 2 * A.card ^ 2 := mul_pow _ _ _

/-- Every twist costs at most the untwisted sum of squared norms. -/
lemma twist_re_lower {p : ℕ} (A : Finset ℕ) (Q : Finset (DirichletCharacter ℂ p))
    (z : ZMod p) :
    -(∑ χ ∈ Q, ‖∑ a ∈ A, χ (a : ZMod p)‖ ^ 2) ≤
      (∑ χ ∈ Q, χ z * (∑ a ∈ A, χ (a : ZMod p)) ^ 2).re := by
  let f := fun χ : DirichletCharacter ℂ p => χ z * (∑ a ∈ A, χ (a : ZMod p)) ^ 2
  have h : |(∑ χ ∈ Q, f χ).re| ≤ ∑ χ ∈ Q, ‖∑ a ∈ A, χ (a : ZMod p)‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le Q f).trans ?_)
    refine sum_le_sum fun χ _ => ?_
    dsimp only [f]
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (DirichletCharacter.norm_le_one χ z)
  exact (abs_le.mp h).1

/-- Use the norm estimate only on the quadratic terms, retaining all cancellation
    among higher-order characters. Here C is the set of nonprincipal characters. -/
lemma split_moment_lower {p : ℕ} (A : Finset ℕ) (C : Finset (DirichletCharacter ℂ p))
    (z : ZMod p)
    (hQ : 4 * (∑ χ ∈ C.filter (fun χ => χ ^ 2 = 1),
      ‖∑ a ∈ A, χ (a : ZMod p)‖ ^ 2) ≤ (A.card : ℝ) ^ 2)
    (hR : -((A.card : ℝ) ^ 2) ≤ 4 *
      (∑ χ ∈ C.filter (fun χ => χ ^ 2 ≠ 1),
        χ z * (∑ a ∈ A, χ (a : ZMod p)) ^ 2).re) :
    -((A.card : ℝ) ^ 2) ≤ 2 *
      (∑ χ ∈ C, χ z * (∑ a ∈ A, χ (a : ZMod p)) ^ 2).re := by
  have h := twist_re_lower A (C.filter (fun χ => χ ^ 2 = 1)) z
  rw [← sum_filter_add_sum_filter_not C (fun χ => χ ^ 2 = 1) _, Complex.add_re]
  linarith only [h, hQ, hR]

/-- Character orthogonality counts one partner for each eligible first factor. -/
lemma moment {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (hlt : ∀ a ∈ A, a < p) (hu : ∀ a ∈ A, (a : ZMod p) ≠ 0)
    (x : ZMod p) (hx : x ≠ 0) :
    (∑ χ : DirichletCharacter ℂ p, χ x⁻¹ * (∑ a ∈ A, χ (a : ZMod p)) ^ 2) =
      ((A.filter fun a : ℕ => (x * (a : ZMod p)⁻¹).val ∈ A).card : ℂ) * p.totient := by
  have pair (a : ℕ) (ha : a ∈ A) :
      (∑ b ∈ A, ∑ χ : DirichletCharacter ℂ p, χ x⁻¹ * χ ((a : ZMod p) * b)) =
        if (x * (a : ZMod p)⁻¹).val ∈ A then (p.totient : ℂ) else 0 := by
    have test (b : ℕ) (hb : b ∈ A) :
        x = (a : ZMod p) * b ↔ (x * (a : ZMod p)⁻¹).val = b := by
      constructor
      · intro h
        rw [h, mul_comm (a : ZMod p), mul_inv_cancel_right₀ (hu a ha),
          ZMod.val_natCast_of_lt (hlt b hb)]
      · intro h
        rw [← h, ZMod.natCast_zmod_val, mul_comm (a : ZMod p),
          inv_mul_cancel_right₀ (hu a ha)]
    calc
      _ = ∑ b ∈ A, if (x * (a : ZMod p)⁻¹).val = b then (p.totient : ℂ) else 0 := by
        refine sum_congr rfl fun b hb => ?_
        simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr hx),
          test b hb]
      _ = _ := by simp
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ χ : DirichletCharacter ℂ p,
          χ x⁻¹ * χ ((a : ZMod p) * b) := by
      simp only [sq, sum_mul, mul_sum, map_mul]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun χ _ => by rw [mul_comm (χ (b : ZMod p))]
    _ = ∑ a ∈ A, if (x * (a : ZMod p)⁻¹).val ∈ A then (p.totient : ℂ) else 0 :=
      sum_congr rfl pair
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem main : H1 → H2 → OMA.R_Green62_green_62_R2.H1 := by
  intro quad cancel
  unfold H1 at quad
  unfold H2 at cancel
  unfold OMA.R_Green62_green_62_R2.H1
  filter_upwards [power_density, quad, cancel] with p hs hq hc
  intro hp x hx
  let : Fact p.Prime := ⟨hp⟩
  let A := (range p).filter IsPrimePow
  let y := (x : ZMod p)
  let B := A.filter fun a : ℕ => (y * (a : ZMod p)⁻¹).val ∈ A
  let T := 2 * (p.sqrt * Nat.log 2 p)
  change T < B.card
  have nz {n : ℕ} (hn : n ≠ 0) (hlt : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    apply hn
    simpa only [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] using congrArg ZMod.val he
  have hy : y ≠ 0 := nz (Nat.ne_of_gt hx.1) hx.2
  have ltA (a : ℕ) (ha : a ∈ A) : a < p := mem_range.mp (mem_filter.mp ha).1
  have uA (a : ℕ) (ha : a ∈ A) : (a : ZMod p) ≠ 0 :=
    nz (mem_filter.mp ha).2.ne_zero (ltA a ha)
  let f := fun χ : DirichletCharacter ℂ p => χ y⁻¹ * (∑ a ∈ A, χ (a : ZMod p)) ^ 2
  have princ : f 1 = (A.card : ℂ) ^ 2 := by
    have es : (∑ a ∈ A, (1 : DirichletCharacter ℂ p) (a : ZMod p)) = (A.card : ℂ) := by
      calc
        _ = ∑ _a ∈ A, (1 : ℂ) := sum_congr rfl fun a ha =>
          MulChar.one_apply (isUnit_iff_ne_zero.mpr (uA a ha))
        _ = _ := by simp
    dsimp only [f]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero hy)), es, one_mul]
  have eq : (∑ χ ∈ univ.erase 1, f χ) + (A.card : ℂ) ^ 2 = (B.card : ℂ) * p.totient := by
    rw [← princ, sum_erase_add _ _ (mem_univ _)]
    exact moment A ltA uA y hy
  have er := congrArg Complex.re eq
  simp only [Complex.add_re, sq, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] at er
  have hc' : -((A.card : ℝ) ^ 2) ≤ 2 * (∑ χ ∈ univ.erase 1, f χ).re :=
    split_moment_lower A (univ.erase 1) y⁻¹ (hq hp) (hc hp x hx)
  have hs' : 2 * (p.totient : ℝ) * T < (A.card : ℝ) ^ 2 := by
    exact_mod_cast (show 2 * p.totient * T < A.card ^ 2 from hs hp)
  by_contra! h
  have hle : (B.card : ℝ) * p.totient ≤ (T : ℝ) * p.totient := by
    exact_mod_cast Nat.mul_le_mul_right p.totient h
  linarith only [er, hc', hs', hle]

end OMA.R_Green62_green_62_R2_H1_R1
