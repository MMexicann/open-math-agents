import OMAStatements.S_oeis_a056608

-- Credit: @MMexicann
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a056608.lean#L19-L141 (via LTS Wiki)
open OMA.S_oeis_a056608 in
theorem OMA.solution : type_of% @OMA.S_oeis_a056608.main := by
  classical
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let q := Nat.nth Nat.Prime (k + 1)
  have hq : q.Prime := Nat.prime_nth_prime _
  have gap : prime (k + 1) < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  let C := fun m : ℕ => 1 < m ∧ ¬ m.Prime
  have inf : (Set.ofPred C).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    exact ⟨2 * (b + 2), ⟨by omega, Nat.not_prime_mul (by decide) (by omega)⟩, by omega⟩
  have mem (i : ℕ) : C (composite i) := Nat.nth_mem_of_infinite inf (i - 1)
  have bound (i : ℕ) : a i ^ 2 ≤ composite i :=
    Nat.minFac_sq_le_self (Nat.zero_lt_of_lt (mem i).1) (mem i).2
  have hsq : C (q ^ 2) := ⟨Nat.one_lt_pow (by decide) hq.one_lt, by
    rw [sq]; exact Nat.not_prime_mul hq.ne_one hq.ne_one⟩
  let N := Nat.count C (q ^ 2) + 1
  have lower {i : ℕ} (hi : 1 ≤ i ∧ i < N) : composite i < q ^ 2 :=
    Nat.nth_lt_of_lt_count (p := C) (k := i - 1) (by omega)
  refine ⟨N, by omega, ?_, ?_, ?_⟩
  · rw [a, show composite N = q ^ 2 from Nat.nth_count hsq]
    exact Nat.prime_eq_prime_of_dvd_pow (Nat.minFac_prime hsq.1.ne') hq (Nat.minFac_dvd _)
  · intro i hi hN he
    exact ((bound i).trans_lt (lower ⟨hi, hN⟩)).ne (congrArg (· ^ 2) he)
  rw [← Set.ncard_coe_finset, A247509]
  refine Set.ncard_congr (fun i _ => composite i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨h, hc⟩ := mem i
    refine ⟨⟨h, hc, ⟨Nat.minFac_prime h.ne', bound i⟩, ?_⟩, ha⟩
    rintro r ⟨hr, hr2⟩
    change r ≤ a i
    rw [ha]
    apply Nat.le_nth_of_lt_nth_succ _ hr
    exact lt_of_not_ge fun h => (Nat.pow_le_pow_left h 2).not_gt
      (hr2.trans_lt (lower (Finset.mem_Ico.mp hi)))
  · intro i j hi hj e
    have := (Nat.nth_injective inf) (show Nat.nth C (i - 1) = Nat.nth C (j - 1) from e)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi hj
    omega
  · rintro x ⟨⟨h, hc, hg⟩, hp⟩
    have hx : x < q ^ 2 := lt_of_not_ge fun hq2 => gap.not_ge (hp ▸ hg.2 ⟨hq, hq2⟩)
    have lt := Nat.count_strict_mono (p := C) ⟨h, hc⟩ hx
    have e : composite (Nat.count C x + 1) = x := Nat.nth_count (p := C) ⟨h, hc⟩
    refine ⟨Nat.count C x + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega, Nat.succ_lt_succ lt⟩, ?_⟩, e⟩
    rw [a, e, hp]
