import OMAStatements.S_oeis_a302641

-- Shorter proof by @MMexicann. Counterexample from Zhi-Wei Sun, OEIS A301471.
-- Adapted from @hkvst's disproof and table of primes.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/98118

def cs : List ℕ := [5, 13, 23, 37, 47, 53, 61, 71, 109, 181, 277, 311, 373, 389, 701, 797,
  853, 1061, 1093, 1117, 1213, 6053, 8293, 15287, 18661, 19853, 23869, 36781, 43319, 51239,
  57269, 60029, 91583, 112621, 229309, 233183, 317591, 2649397, 8204087, 169389023, 2828803631]

theorem bigPrime : Nat.Prime 2828803631 :=
  lucas_primality _ 17 (by reduce_mod_char) fun q h d => by
    obtain ⟨r, hr, e⟩ := (Prime.dvd_prod_iff (L := [2, 5, 31, 61, 227, 659]) h.prime).1 d
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq h (by norm_num)).1 e] <;>
      reduce_mod_char <;> decide

theorem pr : ∀ p ∈ cs, Nat.Prime p := by
  intro p hp
  fin_cases hp <;> first | exact bigPrime | norm_num

theorem tb : ∀ k : Fin 64, ∃ p ∈ cs, (p % 8 = 5 ∨ p % 8 = 7) ∧
    (p : ℤ) ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ) ∧
    ¬ (p : ℤ) ^ 2 ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ) := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302641.main) := by
  intro H
  obtain ⟨k, x, y, e⟩ := H 5884015571 (by norm_num)
  push_cast at e
  have hk : k < 64 := by
    by_contra! h
    linarith [pow_le_pow_right₀ (one_le_two (α := ℤ)) h, sq_nonneg x, sq_nonneg y]
  obtain ⟨p, hp, hm, h, h2⟩ := tb ⟨k, hk⟩
  have := Fact.mk (pr p hp)
  change (5884015571 : ℤ) ^ 2 - 3 * 2 ^ k = _ at e
  rw [e] at h h2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1
      ⟨x / y, by field_simp; linear_combination -h⟩
    omega
  simp [hy] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h hy
  apply h2
  refine dvd_add ?_ (dvd_mul_of_dvd_right ?_ _) <;> gcongr
