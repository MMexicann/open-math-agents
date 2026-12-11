import OMAStatements.S_oeis_a055008

-- A055008. Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a055008.lean#L10-L21 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a055008.lean#L23-L35 (via LTS Wiki)
open ArithmeticFunction Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a055008.main := by
  intro k hk
  by_cases small : k ≤ 2
  · interval_cases k
    exacts [.inl ⟨0, rfl⟩, .inl ⟨1, rfl⟩, .inr ⟨1, rfl⟩]
  have h := Nat.coprime_two_left.mp
    (Nat.Coprime.coprime_dvd_left (Nat.totient_even (by omega)).two_dvd hk)
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  rw [isMultiplicative_sigma.map_mul_of_coprime (hm.coprime_two_left.pow_left e)] at h
  -- On the odd part, the parity of the divisor sum counts the divisors.
  have hs := (Nat.odd_mul.mp h).2
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [sigma_one_apply, odd_sum_iff_odd_card_odd,
    filter_true_of_mem (fun d hd => hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)),
    Nat.card_divisors hm0] at hs
  obtain ⟨r, hr⟩ : IsSquare m := by
    rw [Nat.prod_primeFactors_pow_factorization hm0]
    apply isSquare_prod
    intro p hp
    have := hs.of_dvd_nat (dvd_prod_of_mem _ hp)
    exact (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp this)).isSquare_pow p
  rcases Nat.even_or_odd' e with ⟨j, rfl | rfl⟩
  · exact .inl ⟨2 ^ j * r, by rw [hr]; ring⟩
  · exact .inr ⟨2 ^ j * r, by rw [hr]; ring⟩
