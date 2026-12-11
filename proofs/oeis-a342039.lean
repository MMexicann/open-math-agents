import OMAStatements.S_oeis_a342039

-- Shorter proof by @MMexicann using @jleguina's counterexample (PR #22510).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a342039.lean#L61-L142 (via LTS Wiki)
open ArithmeticFunction OMA.S_oeis_a342039

-- The stronger obstruction 978 ∤ φ(j) suffices because λ(j) divides φ(j).
private lemma small (j : ℕ) (hj : 0 < j) (hlt : j < 4571) : ¬ 978 ∣ j.totient := by
  intro hd
  have h3 : 3 ∣ j.totient := dvd_trans (by decide) hd
  have h : 163 ∣ j.totient := dvd_trans (by decide) hd
  have hp : Nat.Prime 163 := by norm_num
  rw [Nat.totient_eq_div_primeFactors_mul] at h
  rcases hp.dvd_mul.mp h with h | h
  · -- A factor of 163 outside the radical would force 163² ∣ j.
    have R := Nat.prod_primeFactors_dvd j
    have m := hp.mem_primeFactors (dvd_trans h (Nat.div_dvd_of_dvd R)) hj.ne'
    have hs : 163 * 163 ∣ j := dvd_trans
      (Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem id m) 163)
      ((Nat.dvd_div_iff_mul_dvd R).mp h)
    have := Nat.le_of_dvd hj hs
    omega
  · -- The only possible primes congruent to 1 modulo 163 are 653 and 2609.
    obtain ⟨q, hq, t, ht⟩ := hp.prime.exists_mem_finset_dvd h
    obtain ⟨hqP, hqj, _⟩ := Nat.mem_primeFactors.mp hq
    have hq1 := hqP.one_lt
    have hqle := Nat.le_of_dvd hj hqj
    have he : q = 163 * t + 1 := by omega
    have candidates : ∀ u : ℕ, u < 29 → (163 * u + 1).Prime → u = 4 ∨ u = 16 := by
      intro u hu
      interval_cases u <;> norm_num
    have ht' := candidates t (by omega) (by rwa [← he])
    obtain ⟨r, rfl⟩ := hqj
    have hr := Nat.pos_of_mul_pos_left hj
    have hb := Nat.mul_le_mul_right r (show 653 ≤ q by omega)
    have hn : ¬ q ∣ r := fun d => by have := Nat.le_of_dvd hr d; omega
    rw [Nat.totient_mul_of_prime_of_not_dvd hqP hn] at h3
    have hsmall : ∀ i : ℕ, 1 ≤ i → i < 7 → ¬ 3 ∣ i.totient := by decide +kernel
    exact hsmall r hr (by omega) ((Nat.prime_three.dvd_mul.mp h3).resolve_left (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a342039.lean#L22-L26 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a342039.lean#L55-L58 (via LTS Wiki)
private lemma witness : IsA307437 489 4571 := by
  refine ⟨by decide, ?_, fun j h0 hj d => small j h0 hj (dvd_trans d (carmichael_dvd_totient j))⟩
  have lam {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : carmichael q = q - 1 := by
    simpa [Nat.totient_prime hq] using carmichael_pow_of_prime_ne_two 1 hq h2
  change 2 * 489 ∣ carmichael (7 * 653)
  rw [carmichael_mul (by decide : Nat.Coprime 7 653), lam Nat.prime_seven (by decide),
    lam (by norm_num : Nat.Prime 653) (by decide)]
  decide

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a342039.lean#L139-L142 (via LTS Wiki)
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342039.main) := by
  intro h
  exact (by decide : ¬ ((653 : ℕ) - 1 ≤ 489))
    (h 653 489 4571 (by norm_num) (by decide) witness (by decide) (by decide))
