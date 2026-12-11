import OMAReductions.R_OeisA215926_conjecture_2_R2

-- Step OeisA215926.conjecture_2.R2.H2: hypothesis H2 of reduction OeisA215926.conjecture_2.R2
-- Credit: @MMexicann
-- H2 := ∀ m : ℕ, 1 ≤ m → ∀ n : ℕ, 2 ≤ n → a n = 2 ^ m → nextPrimeTwoPow m ≤ n

open OeisA215926

-- Adapted from @caa1982's divisor sum argument and @desenyon's lift to multiples.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/OeisA215926.conjecture_2.R1.H2.lean#L6-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/OeisA215926.conjecture_2.R1.H2.lean#L18-L33 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA215926.conjecture_2.R1.lean#L22-L28 (via LTS Wiki)
private lemma nondeficient_of_small_factor {n q j : ℕ} (hn : 0 < n) (hq : q.Prime)
    (ho : Odd q) (hd : q ∣ n) (hs : q < 2 ^ (j + 1)) :
    (2 ^ j * n).Perfect ∨ (2 ^ j * n).Abundant := by
  have hsum : (∑ d ∈ (2 ^ j).divisors, d) + 1 = 2 * 2 ^ j := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, ← pow_succ']
    simpa only [Function.Embedding.coeFn_mk, one_add_one_eq_two, mul_one] using
      geom_sum_mul_add (1 : ℕ) (j + 1)
  have hcop := (Nat.coprime_two_left.mpr ho).pow_left j
  have hqpos := hq.pos
  have hi : 2 ≤ (2 ^ j * q).abundancyIndex := by
    rw [Nat.abundancyIndex, le_div_iff₀ (by positivity)]
    norm_cast
    rw [hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
    rw [pow_succ'] at hs
    nlinarith [congrArg (· * q) hsum]
  have hpos : 0 < 2 ^ j * n := by positivity
  have h := hi.trans (Nat.abundancyIndex_le_of_dvd hpos.ne' (Nat.mul_dvd_mul_left _ hd))
  rw [Nat.abundancyIndex, le_div_iff₀ (by positivity)] at h
  norm_cast at h
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, Nat.abundant_iff_sum_divisors]
  omega

-- The lower-bound argument in @desenyon's R1 can use an arbitrary odd prime
-- divisor. The only other case is when n itself is a power of two.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/OeisA215926.conjecture_2.R1.lean#L47-L106 (via LTS Wiki)
theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R2.H2 := by
  intro m hm n hn ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let T := {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}
  change sInf T = 2 ^ (j + 1) at ha
  have hne : T.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, Nat.sInf_empty] at ha
    exact (Nat.two_pow_pos _).ne ha
  have hmem : 2 ^ (j + 1) ∈ T := ha ▸ Nat.sInf_mem hne
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, rfl⟩ | ⟨q, hq, hd, ho⟩
  · have hprod := hmem.2
    rw [← pow_add] at hprod
    have hdef := (Nat.deficient_iff_not_abundant_and_not_perfect
      (by positivity : 2 ^ (j + 1 + k) ≠ 0)).mp Nat.prime_two.deficient_pow
    exact False.elim (hprod.elim hdef.2 hdef.1)
  · have hlarge : 2 ^ (j + 1) < q := by
      by_contra! hle
      have hsmall : q < 2 ^ (j + 1) := by
        obtain ⟨t, ht⟩ := ho
        rw [pow_succ] at hle ⊢
        omega
      have hprev : 2 ^ j ∈ T :=
        ⟨Nat.prime_two.deficient_pow, nondeficient_of_small_factor (by omega) hq ho hd hsmall⟩
      have hmin := Nat.sInf_le hprev
      rw [ha, pow_succ] at hmin
      have := Nat.two_pow_pos j
      omega
    exact (Nat.sInf_le (s := {p : ℕ | 2 ^ (j + 1) < p ∧ p.Prime}) (m := q) ⟨hlarge, hq⟩).trans
      (Nat.le_of_dvd (by omega) hd)

