import OMAReductions.R_oeis_a254337_R1
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Reduction oeis-a254337.R1.H1.R1 of step oeis-a254337.R1.H1
-- Credit: @MMexicann

namespace OMA.R_oeis_a254337_R1_H1_R1

open Finset OMA.S_oeis_a254337

-- Greedily test only the entire prefix and only even candidates after 0,1.
def H1 : Prop := ∃ b : ℕ → ℕ, b 0 = 0 ∧ b 1 = 1 ∧ ∀ n : ℕ, 2 ≤ n →
    4 ≤ b n ∧ Even (b n) ∧ (∀ j < n, b j ≠ b n) ∧
    ¬ Nat.Prime ((∑ k ∈ Finset.range n, b k) + b n) ∧
    ∀ m : ℕ, 4 ≤ m → Even m → m < b n →
      (∃ j < n, b j = m) ∨ Nat.Prime ((∑ k ∈ Finset.range n, b k) + m)

-- An additive covering by translates of the primes with 1 adjoined.
def H2 : Prop := ∀ b : ℕ → ℕ, b 0 = 0 → b 1 = 1 →
    (∀ n : ℕ, 2 ≤ n → 4 ≤ b n ∧ Even (b n) ∧ (∀ j < n, b j ≠ b n) ∧
    ¬ Nat.Prime ((∑ k ∈ Finset.range n, b k) + b n) ∧
    ∀ m : ℕ, 4 ≤ m → Even m → m < b n →
      (∃ j < n, b j = m) ∨ Nat.Prime ((∑ k ∈ Finset.range n, b k) + m)) →
    ∀ N : ℕ, 2 ≤ N → Even N →
      ∃ j : ℕ, 2 ≤ j ∧ ∃ q : ℕ, (q = 1 ∨ q.Prime) ∧
        N = (∑ k ∈ Finset.range j, b k) + q

-- For comparison, every valid sequence with the claimed parity gives this cover.
lemma coverage_of_parity {a : ℕ → ℕ} (ha : OMA.S_oeis_a254337.IsLexEarliest a)
    (h0 : a 0 = 0) (h1 : a 1 = 1) (he : ∀ k ≥ 2, Even (a k)) :
    ∀ N : ℕ, 2 ≤ N → Even N →
      ∃ j : ℕ, 2 ≤ j ∧ ∃ q : ℕ, (q = 1 ∨ q.Prime) ∧
        N = (∑ k ∈ Finset.range j, a k) + q := by
  let s (n : ℕ) := ∑ k ∈ Finset.range n, a k
  have step (n : ℕ) : s (n + 1) = s n + a n := Finset.sum_range_succ a n
  have base : s 2 = 1 := by
    rw [step 1, step 0]
    simp [s, h0, h1]
  have bounds (k : ℕ) : k + 1 ≤ s (k + 2) ∧ s (k + 2) % 2 = 1 := by
    induction k with
    | zero => rw [base]; omega
    | succ k ih =>
      have hn : a (k + 2) ≠ 0 := by
        intro hz
        have := ha.1.1 (hz.trans h0.symm)
        omega
      obtain ⟨r, hr⟩ := he (k + 2) (by omega)
      rw [show k.succ + 2 = k + 2 + 1 by omega, step (k + 2)]
      omega
  intro N hN hE
  -- Locate the gap containing N by descending from any larger prefix sum.
  have gap (t : ℕ) (ht : N < s (t + 2)) :
      ∃ k : ℕ, s (k + 2) ≤ N ∧ N < s (k + 2) + a (k + 2) := by
    induction t with
    | zero => rw [base] at ht; omega
    | succ t ih =>
      by_cases h : s (t + 2) ≤ N
      · exact ⟨t, h, by rw [← step]; exact ht⟩
      · exact ih (by omega)
  obtain ⟨k, hlo, hhi⟩ := gap N (by have := (bounds N).1; omega)
  obtain ⟨hpos, hodd⟩ := bounds k
  let m := N - s (k + 2)
  have hrepr : N = s (k + 2) + m := (Nat.add_sub_of_le hlo).symm
  have heN : N % 2 = 0 := Nat.even_iff.mp hE
  have hm : m % 2 = 1 := by omega
  by_cases hm1 : m = 1
  · exact ⟨k + 2, by omega, m, Or.inl hm1, hrepr⟩
  rcases ha.2 (k + 2) m (by omega) with ⟨j, _, hj⟩ | ⟨i, hi, hp⟩
  · by_cases hj2 : 2 ≤ j
    · have := Nat.even_iff.mp (he j hj2)
      omega
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> omega
  · let q := (∑ l ∈ Finset.Ico i (k + 2), a l) + m
    have hrep : N = s i + q := by
      unfold s q
      rw [← add_assoc, Finset.sum_range_add_sum_Ico a hi]
      exact hrepr
    refine ⟨i, ?_, q, Or.inr hp, hrep⟩
    by_contra hi2
    have hz : s i = 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [s, h0]
    rw [hz, zero_add] at hrep
    have hprime : N.Prime := hrep.symm ▸ (show q.Prime from hp)
    have := hprime.even_iff.mp hE
    omega

lemma reject_even {a b : ℕ → ℕ} (ha : OMA.S_oeis_a254337.IsLexEarliest a) {n : ℕ}
    (hprev : ∀ i < n, a i = b i) (h0 : b 0 = 0)
    (he : ∀ k, 2 ≤ k → k < n → Even (b k)) {m : ℕ} (hm : 4 ≤ m) (hme : Even m)
    (hf : ∀ j < n, b j ≠ m) (hp : ¬ Nat.Prime ((∑ k ∈ Finset.range n, b k) + m)) :
    a n ≤ m := by
  apply le_of_not_gt
  intro hlt
  rcases ha.2 n m hlt with ⟨j, hj, hjm⟩ | ⟨i, hi, hprime⟩
  · exact hf j hj ((hprev j hj).symm.trans hjm)
  have hs : (∑ k ∈ Finset.Ico i n, a k) = ∑ k ∈ Finset.Ico i n, b k :=
    Finset.sum_congr rfl fun k hk => hprev k (Finset.mem_Ico.mp hk).2
  rw [hs] at hprime
  by_cases h : i ≤ 1
  · have hz : (∑ k ∈ Finset.range i, b k) = 0 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [h0]
    rw [← Finset.sum_range_add_sum_Ico b hi, hz, zero_add] at hp
    exact hp hprime
  · have hd : 2 ∣ ∑ k ∈ Finset.Ico i n, b k := by
      apply Finset.dvd_sum
      intro k hk
      obtain ⟨hik, hkn⟩ := Finset.mem_Ico.mp hk
      exact (he k (by omega) hkn).two_dvd
    have := (Nat.dvd_prime hprime).mp (dvd_add hd hme.two_dvd)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a254337_R1.H1 := by
  rintro ⟨b, hb0, hb1, hb⟩ hcover a ha
  have ha0 : a 0 = 0 := by
    by_contra h
    rcases ha.2 0 0 (by omega) with ⟨j, hj, _⟩ | ⟨i, hi, hp⟩
    · omega
    · obtain rfl : i = 0 := by omega
      exact Nat.not_prime_zero (by simpa using hp)
  have ha1 : a 1 = 1 := by
    have hne : a 1 ≠ 0 := fun h => Nat.one_ne_zero (ha.1.1 (h.trans ha0.symm))
    by_contra h
    rcases ha.2 1 1 (by omega) with ⟨j, hj, hj'⟩ | ⟨i, hi, hp⟩
    · obtain rfl : j = 0 := by omega
      omega
    · have hz : (∑ k ∈ Ico i 1, a k) = 0 := by
        apply sum_eq_zero
        intro k hk
        have := (mem_Ico.mp hk).2
        rwa [show k = 0 by omega]
      exact Nat.not_prime_one (by simpa [hz] using hp)
  let s (n : ℕ) := ∑ k ∈ range n, b k
  have step (n : ℕ) : s (n + 1) = s n + b n := sum_range_succ b n
  have mono : Monotone s := monotone_nat_of_le_succ fun i => by rw [step]; omega
  have odd (n : ℕ) (hn : 2 ≤ n) : s n % 2 = 1 := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [step 1, step 0]
      simp [s, hb0, hb1]
    | succ k hk ih =>
      have := Nat.even_iff.mp (hb k hk).2.1
      rw [step k]
      omega
  have eq (n : ℕ) : a n = b n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 2 ≤ n
      case neg =>
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> omega
      obtain ⟨h4, he, hf, hp, hmin⟩ := hb n hn
      refine le_antisymm (reject_even ha ih hb0 (fun k hk _ => (hb k hk).2.1) h4 he hf hp) ?_
      apply le_of_not_gt
      intro hlt
      have fresh (j : ℕ) (hj : j < n) : b j ≠ a n :=
        fun e => hj.ne (ha.1.1 ((ih j hj).trans e))
      have hma : 2 ≤ a n := by
        have := fresh 0 (by omega)
        have := fresh 1 (by omega)
        omega
      -- A prime representation beginning anywhere in this prefix is impossible.
      have noPrime (j : ℕ) (hj : j ≤ n) (q : ℕ) (hq : q.Prime)
          (hs : s n + a n = s j + q) : False := by
        apply ha.1.2 j n hj
        have ht : (∑ k ∈ Ico j n, a k) = ∑ k ∈ Ico j n, b k :=
          sum_congr rfl fun k hk => ih k (mem_Ico.mp hk).2
        have hs' : s j + (∑ k ∈ Ico j n, b k) = s n := sum_range_add_sum_Ico b hj
        rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top hj, ht,
          show (∑ k ∈ Ico j n, b k) + a n = q by omega]
        exact hq
      by_cases hm : Even (a n)
      · have ht : a n ≠ 2 := by
          intro h
          exact noPrime n le_rfl 2 Nat.prime_two (by rw [h])
        have := Nat.even_iff.mp hm
        rcases hmin (a n) (by omega) hm hlt with ⟨j, hj, heq⟩ | hpr
        · exact fresh j hj heq
        · exact noPrime 0 (Nat.zero_le _) _ hpr (by simp [s])
      · have ho := odd n hn
        rw [Nat.even_iff] at hm
        obtain ⟨j, _, q, hq, hs⟩ := hcover b hb0 hb1 hb (s n + a n)
          (by omega) (Nat.even_iff.mpr (by omega))
        change s n + a n = s j + q at hs
        have hj : j ≤ n := by
          by_contra! h
          have := mono (show n + 1 ≤ j from h)
          rw [step n] at this
          omega
        have := mono hj
        exact noPrime j hj q (hq.resolve_left (by omega)) hs
  intro k hk
  rw [eq k]
  exact (hb k hk).2.1

end OMA.R_oeis_a254337_R1_H1_R1
