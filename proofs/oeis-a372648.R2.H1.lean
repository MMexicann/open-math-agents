import OMAReductions.R_oeis_a372648_R2

-- Step oeis-a372648.R2.H1: hypothesis H1 of reduction oeis-a372648.R2
-- Credit: @MMexicann

-- Each offset rules out at most one residue class for t. Once all the
-- offsets vanish modulo r, the forbidden class is already covered by j = 0.
private lemma avoid_offsets {r q : ℕ} (hr : 2 ≤ r) (hc : Nat.Coprime r q)
    (b : ℕ) (u : ℕ → ℕ) (hu : u 0 = 0) (htail : ∀ j, r - 1 ≤ j → r ∣ u j) :
    ∃ t : ℕ, ∀ j : ℕ, ¬ r ∣ q * t + b + u j := by
  by_contra h
  have bad (t : ℕ) : ∃ j, j < r - 1 ∧ r ∣ q * t + b + u j := by
    obtain ⟨j, hj⟩ := not_forall.mp (not_exists.mp h t)
    have hd := Classical.not_not.mp hj
    by_cases hj' : j < r - 1
    · exact ⟨j, hj', hd⟩
    · refine ⟨0, by omega, ?_⟩
      rw [hu, Nat.add_zero]
      exact (Nat.dvd_add_left (htail j (le_of_not_gt hj'))).mp hd
  let f (t : ℕ) := Classical.choose (bad t)
  have hf (t : ℕ) : f t < r - 1 ∧ r ∣ q * t + b + u (f t) :=
    Classical.choose_spec (bad t)
  have hcard : (Finset.range r).card ≤ (Finset.range (r - 1)).card := by
    refine Finset.card_le_card_of_injOn f (fun t _ => Finset.mem_range.mpr (hf t).1) ?_
    intro x hx y hy hxy
    have hdx := (hf x).2
    rw [hxy] at hdx
    have he := hdx.modEq_zero_nat.trans (hf y).2.zero_modEq_nat
    have hm := Nat.ModEq.add_right_cancel' b (Nat.ModEq.add_right_cancel' _ he)
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hm).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  rw [Finset.card_range, Finset.card_range] at hcard
  omega

theorem OMA.solution : OMA.R_oeis_a372648_R2.H1 := by
  unfold OMA.R_oeis_a372648_R2.H1
  intro P offset start admissible n _
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (P n + 1)
  refine ⟨q, hprime, hq, ?_⟩
  intro r hr
  by_cases he : r = q
  · subst r
    have hpos (j : ℕ) : 0 < P j := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
    have hmono : StrictMono P := by
      refine strictMono_nat_of_lt_succ fun i => ?_
      change P i < ∏ j ∈ Finset.range (i + 1), Nat.nth Nat.Prime j
      rw [Finset.prod_range_succ]
      exact lt_mul_of_one_lt_right (hpos i) (Nat.prime_nth_prime i).one_lt
    refine ⟨0, ?_⟩
    intro j hj
    have hs : offset j < P n := by
      dsimp [offset]
      split
      · exact hpos n
      · exact hmono hj
    change ¬ q ∣ q * 0 + (q - P n) + offset j
    rw [Nat.mul_zero, Nat.zero_add]
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < q - P n + offset j) hd
    omega
  · have htail (j : ℕ) (hj : r - 1 ≤ j) : r ∣ offset j := by
      let i := Nat.count Nat.Prime r
      have hi : Nat.nth Nat.Prime i = r := Nat.nth_count hr
      have hle := Nat.add_two_le_nth_prime i
      rw [hi] at hle
      have hd := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
        (Finset.mem_range.mpr (show i < j by omega))
      rw [hi] at hd
      change r ∣ if j = 0 then 0 else P j
      split
      · exact dvd_zero r
      · exact hd
    obtain ⟨t, ht⟩ := avoid_offsets hr.two_le ((Nat.coprime_primes hr hprime).mpr he)
      (q - P n) offset (by simp [offset]) htail
    exact ⟨t, fun j _ => ht j⟩

