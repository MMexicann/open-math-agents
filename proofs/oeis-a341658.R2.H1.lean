import OMAReductions.R_oeis_a341658_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring

theorem OMA.solution : OMA.R_oeis_a341658_R2.H1 := by
  intro k hk _ hq hr
  have coprime24 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Nat.Coprime 24 p := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by decide, Nat.coprime_mul_iff_left]
    exact ⟨((Nat.coprime_primes Nat.prime_two hp).2 (by omega)).pow_left 3,
      (Nat.coprime_primes Nat.prime_three hp).2 (by omega)⟩
  have hqr : (6 * k + 1).Coprime (4 * k + 1) :=
    (Nat.coprime_primes hq hr).2 (by omega)
  have h24 : (24 : ℕ).Coprime ((6 * k + 1) * (4 * k + 1)) :=
    Nat.coprime_mul_iff_right.mpr
      ⟨coprime24 hq (by omega), coprime24 hr (by omega)⟩
  have hfactor : (24 * k + 5) ^ 2 - 1 = 24 * ((6 * k + 1) * (4 * k + 1)) := by
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hfactor, h24.card_divisors_mul, hqr.card_divisors_mul, hq.divisors, hr.divisors]
  have hcount : (24 : ℕ).divisors.card = 8 := by decide
  rw [hcount, Finset.card_pair_eq_two_iff.mpr (Ne.symm hq.ne_one),
    Finset.card_pair_eq_two_iff.mpr (Ne.symm hr.ne_one)]
