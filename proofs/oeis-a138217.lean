import OMAStatements.S_oeis_a138217

-- A138217. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/proofs/oeis-a138217.lean#L7-L116 (via LTS Wiki)
open OMA.S_oeis_a138217

theorem OMA.solution : type_of% @OMA.S_oeis_a138217.main := by
  have h1 : ordTwo 1 = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
  have ord (k : ℕ) : ordTwo (3 ^ k) = (3 ^ k : ℕ).totient := by
    cases k with
    | zero => simpa using h1
    | succ k =>
      let x : ZMod (3 ^ (k+1)) := 2
      -- Reduction modulo 3 forces the order to be even. Squaring then halves it.
      have he : 2 ∣ orderOf x := by
        have h : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
        rw [← h, orderOf_dvd_iff_pow_eq_one]
        simpa only [x, map_pow, map_one, map_ofNat] using congrArg
          (ZMod.castHom (dvd_pow_self 3 k.succ_ne_zero) (ZMod 3)) (pow_orderOf_eq_one x)
      have h := ZMod.orderOf_one_add_prime Nat.prime_three (by decide) k
      rw [show (1 + (↑(3 : ℕ)) : ZMod (3 ^ (k+1))) = x ^ 2 by norm_num [x],
        orderOf_pow_of_dvd (by decide) he] at h
      rw [Nat.totient_prime_pow_succ Nat.prime_three]
      exact (Nat.div_mul_cancel he).symm.trans (congrArg (· * 2) h)
  have ex (k : ℕ) : excess (3 ^ k) = k * (3 ^ k : ℕ).totient := by
    have term (i : ℕ) : (3 ^ i : ℕ).totient / ordTwo (3 ^ i) = 1 := by
      rw [ord, Nat.div_self (Nat.totient_pos.mpr (by positivity))]
    rw [excess, ord, Nat.sum_divisors_prime_pow Nat.prime_three]
    simp [term, mul_comm]
  refine ⟨?_, ex, ?_⟩
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 3 ^ (k+2))
      (fun i j e => by simpa using Nat.pow_right_injective (by decide : 2 ≤ 3) e) fun k =>
      ⟨one_lt_pow₀ (by decide) (by omega), Nat.Prime.not_prime_pow (by omega),
        Odd.pow (by decide), ?_⟩
    rw [ex]
    exact dvd_mul_left _ _
  · -- Both moduli have the same least positive exponent. Test it using natural remainders.
    have o (d : ℕ) (hd : d = 1093 ∨ d = 1093 ^ 2) : ordTwo d = 364 := by
      have t (r : ℕ) : (2 : ZMod d) ^ r = 1 ↔ (2 : ℕ) ^ r % d = 1 % d := by
        rw [← Nat.cast_ofNat (R := ZMod d), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod d),
          ZMod.natCast_eq_natCast_iff']
      rw [ordTwo, orderOf_eq_iff (by decide : 0 < 364)]
      simp only [ne_eq, t]
      rcases hd with rfl | rfl <;> decide +kernel
    have hp : Nat.Prime 1093 := by norm_num
    have hφ : Nat.totient (1093 ^ 2) = 1193556 := Nat.totient_prime_pow_succ hp 1
    rintro ⟨_, hd⟩
    rw [excess, Nat.sum_divisors_prime_pow hp] at hd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.totient_one, h1, o _ (.inl rfl), o _ (.inr rfl), Nat.totient_prime hp, hφ] at hd
    norm_num at hd
