import OMAReductions.R_oeis_a346211_R1
import Mathlib

-- Credit: @MMexicann
-- Related work: PR #227929 and the A099118 reduction use distinct critical primes.
-- Here the original integer disappears. Search two lists of divisors instead.
-- The split L * D of the p-free residual can balance the two list sizes.
-- For each y from the second list there are just two residue classes to look up
-- in the first. Only matches require testing the complementary quotient.

open OMA.S_oeis_a346211

namespace OMA.R_oeis_a346211_R1_H2_R2

-- The two-adic sieve.
def H1 : Prop :=
  ∀ k q : ℕ, 0 < k → q.Prime → 2 < q → 2 * q ∣ k →
    let A := 2 ^ ((k-1).factorial.factorization 2 + 1)
    let B := q ^ ((k-1).factorial.factorization q + 1)
    let R := k.factorial / (A * B)
    ∃ L D : ℕ, R / 2 ^ R.factorization 2 = L * D ∧
      ∀ x ∈ L.divisors, ∀ y ∈ D.divisors,
        let t := B * (x * y)
        let z := ((B * y : ℕ) : ZMod A)⁻¹
        60 < t → (t-1) * t ≤ k.factorial →
          (z = (x : ZMod A) → ¬ (t-1) / A ∣ R / (x*y)) ∧
          (z = -(x : ZMod A) → ¬ (t+1) / A ∣ R / (x*y))

-- The odd-prime sieve.
def H2 : Prop :=
  ∀ k p q : ℕ, 0 < k → p.Prime → q.Prime → 2 < p → p < q → p * q ∣ k →
    let A := p ^ ((k-1).factorial.factorization p + 1)
    let B := q ^ ((k-1).factorial.factorization q + 1)
    let R := k.factorial / (A * B)
    ∃ L D : ℕ, R / p ^ R.factorization p = L * D ∧
      ∀ x ∈ L.divisors, ∀ y ∈ D.divisors,
        let t := B * (x * y)
        let z := ((B * y : ℕ) : ZMod A)⁻¹
        60 < t → (t-1) * t ≤ k.factorial →
          (z = (x : ZMod A) → ¬ (t-1) / A ∣ R / (x*y)) ∧
          (z = -(x : ZMod A) → ¬ (t+1) / A ∣ R / (x*y))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/oeis-a099118.R2.lean#L55-L79 (via LTS Wiki)
-- Adapted to the positive-index convention for K.
lemma critical {n k : ℕ} (hn : 60 < n) (eq : K n = k) :
    0 < k ∧ n ∣ k.factorial ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p ∣ n ∧
      p ^ ((k-1).factorial.factorization p + 1) ∣ n := by
  have hn' : 0 < n := by omega
  have hit : 0 < K n ∧ n ∣ (K n).factorial :=
    Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ n ∣ t.factorial})
      ⟨n, hn', Nat.dvd_factorial hn' le_rfl⟩
  rw [eq] at hit
  obtain ⟨hk, yes⟩ := hit
  have hlarge : 1 < k := by
    by_contra! h
    rw [show k = 1 by omega] at yes
    have := Nat.le_of_dvd (Nat.factorial_pos _) yes
    norm_num at this
    omega
  have no : ¬ n ∣ (k-1).factorial := by
    intro hd
    have bound : K n ≤ k - 1 :=
      Nat.sInf_le (s := {t : ℕ | 0 < t ∧ n ∣ t.factorial}) ⟨by omega, hd⟩
    omega
  rw [← Nat.factorization_le_iff_dvd hn'.ne' (Nat.factorial_ne_zero _), Finsupp.le_def] at no
  push Not at no
  obtain ⟨p, above⟩ := no
  have prime : p.Prime := by
    by_contra bad
    have := Nat.factorization_eq_zero_of_not_prime n bad
    omega
  have upper := (Nat.factorization_le_iff_dvd hn'.ne' (Nat.factorial_ne_zero _)).mpr yes p
  have step : k.factorial = k * (k-1).factorial := by
    nth_rw 1 [show k = (k-1)+1 by omega]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
  rw [step, Nat.factorization_mul hk.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply] at upper
  exact ⟨hk, yes, p, prime,
    (prime.dvd_iff_one_le_factorization hk.ne').mpr (by omega),
    (prime.dvd_iff_one_le_factorization hn'.ne').mpr (by omega),
    (prime.pow_dvd_iff_le_factorization hn'.ne').mpr (by omega)⟩

-- Write a = A*u and b = B*v. Consecutiveness forces p to be absent
-- from v, so v splits over L and D even when these are not coprime.
-- The two signs of b - a give the two modular lookups in the sieve.
lemma sieve {k p A B a b : ℕ} (hb : 60 < b)
    (near : a + 1 = b ∨ b + 1 = a) (prod : a * b ∣ k.factorial)
    (hA : 0 < A) (da : A ∣ a) (db : B ∣ b) (np : ¬ p ∣ b)
    (test :
      let R := k.factorial / (A * B)
      ∃ L D : ℕ, R / p ^ R.factorization p = L * D ∧
        ∀ x ∈ L.divisors, ∀ y ∈ D.divisors,
          let t := B * (x * y)
          let z := ((B * y : ℕ) : ZMod A)⁻¹
          60 < t → (t-1) * t ≤ k.factorial →
            (z = (x : ZMod A) → ¬ (t-1) / A ∣ R / (x*y)) ∧
            (z = -(x : ZMod A) → ¬ (t+1) / A ∣ R / (x*y))) : False := by
  let R := k.factorial / (A * B)
  obtain ⟨u, au⟩ := da
  obtain ⟨v, bv⟩ := db
  have div : A * B * (u * v) ∣ k.factorial := by
    rw [show A * B * (u * v) = a * b by rw [au, bv]; ring]
    exact prod
  have uv : u * v ∣ R := Nat.dvd_div_of_mul_dvd div
  have nz : R ≠ 0 := by
    have hab := (dvd_mul_right (A*B) (u*v)).trans div
    have bpos : 0 < B := by
      by_contra! h
      rw [show B = 0 by omega, zero_mul] at bv
      omega
    have abpos := Nat.mul_pos hA bpos
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hab) abpos).ne'
  have nv : ¬ p ∣ v := fun h => np (h.trans ⟨B, bv.trans (Nat.mul_comm B v)⟩)
  have vv := Nat.dvd_ordCompl_of_dvd_not_dvd ((dvd_mul_left v u).trans uv) nv
  have nonzero := (Nat.ordCompl_pos p nz).ne'
  obtain ⟨L, D, split, check⟩ := test
  change R / p ^ R.factorization p = L * D at split
  rw [split] at vv nonzero
  obtain ⟨x, y, dx, dy, xy⟩ := exists_dvd_and_dvd_of_dvd_mul vv
  have small := (Nat.mul_le_mul_right b (show b - 1 ≤ a by omega)).trans
    (Nat.le_of_dvd (Nat.factorial_pos _) prod)
  have sieveTest := check x (Nat.mem_divisors.mpr ⟨dx, left_ne_zero_of_mul nonzero⟩)
    y (Nat.mem_divisors.mpr ⟨dy, right_ne_zero_of_mul nonzero⟩)
  dsimp only at sieveTest
  rw [← xy, ← bv] at sieveTest
  obtain ⟨plus, minus⟩ := sieveTest hb small
  have t : B*y*x = b := by
    rw [bv, xy]
    ring
  have du : u ∣ R / v := Nat.dvd_div_of_mul_dvd_right uv
  rcases near with h | h
  · have eq : B*y*x = A*u + 1 := by rw [t, ← au, h]
    have z : ((B*y : ℕ) : ZMod A) * (x : ZMod A) = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one] using congrArg (fun w : ℕ => (w : ZMod A)) eq
    apply plus (ZMod.inv_eq_of_mul_eq_one _ _ _ z)
    rw [← h, Nat.add_sub_cancel, au, Nat.mul_div_cancel_left _ hA]
    exact du
  · have eq : B*y*x + 1 = A*u := by rw [t, ← au, h]
    have z : ((B*y : ℕ) : ZMod A) * (x : ZMod A) + 1 = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_mul, Nat.cast_one]
        using congrArg (fun w : ℕ => (w : ZMod A)) eq
    have zn : ((B*y : ℕ) : ZMod A) * -(x : ZMod A) = 1 := by
      rw [mul_neg, eq_neg_of_add_eq_zero_left z, neg_neg]
    apply minus (ZMod.inv_eq_of_mul_eq_one _ _ _ zn)
    rw [h, au, Nat.mul_div_cancel_left _ hA]
    exact du

theorem main : H1 → H2 → OMA.R_oeis_a346211_R1.H2 := by
  intro two odd m hm eq
  let k := K m
  obtain ⟨hk, dm, p, P, pk, pm, dp⟩ := critical hm (show K m = k from rfl)
  obtain ⟨_, dn, q, Q, qk, qn, dq⟩ :=
    critical (n := m + 1) (by omega) (show K (m+1) = k from eq.symm)
  have cop : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (by simp)
  have notp : ¬ p ∣ m + 1 := P.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left pm cop)
  have notq : ¬ q ∣ m := Q.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left qn cop.symm)
  have neq : p ≠ q := by
    intro h
    exact notp (h.symm ▸ qn)
  have pq := ((Nat.coprime_primes P Q).mpr neq).mul_dvd_of_dvd_of_dvd pk qk
  have mn := cop.mul_dvd_of_dvd_of_dvd dm dn
  have hn : 60 < m+1 := by omega
  -- The smaller critical prime determines the modulus, regardless of
  -- which of the two consecutive numbers supplied it.
  rcases lt_or_gt_of_ne neq with h | h
  · by_cases e : p = 2
    · subst p
      exact sieve hn (Or.inl rfl) mn (Nat.pow_pos P.pos) dp dq notp (two k q hk Q h pq)
    · exact sieve hn (Or.inl rfl) mn (Nat.pow_pos P.pos) dp dq notp
        (odd k p q hk P Q (by have := P.two_le; omega) h pq)
  · rw [Nat.mul_comm] at pq mn
    by_cases e : q = 2
    · subst q
      exact sieve hm (Or.inr rfl) mn (Nat.pow_pos Q.pos) dq dp notq (two k p hk P h pq)
    · exact sieve hm (Or.inr rfl) mn (Nat.pow_pos Q.pos) dq dp notq
        (odd k q p hk Q P (by have := Q.two_le; omega) h pq)

end OMA.R_oeis_a346211_R1_H2_R2
