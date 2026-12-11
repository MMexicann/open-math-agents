import OMAStatements.S_oeis_a316111

-- Credit: @MMexicann
-- Adapted from the proof by @schulzee.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a316111.lean#L26-L145 (via LTS Wiki)

open Finset

-- Multiply the geometric sum congruence by n to obtain a congruence modulo n³.
private lemma pair_dvd {n : ℕ} (ho : Odd n) (x : ℤ) :
    (n : ℤ) ^ 3 ∣ ((n : ℤ) - x) ^ n + x ^ n - (n : ℤ) ^ 2 * x ^ (n - 1) := by
  have e := geom_sum₂_mul (-x + n) (-x) n
  rw [add_sub_cancel_left, ho.neg_pow, sub_neg_eq_add] at e
  have h := mul_dvd_mul_right (odd_sq_dvd_geom_sum₂_sub (-x) 1 ho) (n : ℤ)
  rw [mul_one, sub_mul, e, neg_add_eq_sub, (Nat.Odd.sub_odd ho odd_one).neg_pow,
    mul_right_comm (n : ℤ), ← pow_two, ← pow_succ] at h
  exact h

private lemma cube_dvd {n b : ℕ} (hn : 1 < n) (hb : 0 < b) (ho : Odd n)
    (u : b.Coprime n) (v : (b ^ (n - 1) - 1).Coprime n) :
    n ^ 3 ∣ ∑ k ∈ Icc 1 (n - 1), k ^ n := by
  have : NeZero n := ⟨by omega⟩
  have hs : (n : ℤ) ∣ ∑ k ∈ Icc 1 (n - 1), (k : ℤ) ^ (n - 1) := by
    -- Multiplication by b permutes the residue classes.
    have h := Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime b u))
      (fun x => x ^ (n - 1))
    simp only [Units.mulLeft_apply, ZMod.coe_unitOfCoprime, mul_pow, ← mul_sum] at h
    have hz : ∑ x : ZMod n, x ^ (n - 1) = 0 := by
      apply (Units.mul_right_eq_zero (ZMod.unitOfCoprime _ v)).mp
      rw [ZMod.coe_unitOfCoprime, Nat.cast_sub (Nat.one_le_pow _ _ hb),
        Nat.cast_pow, Nat.cast_one, sub_mul, h, one_mul, sub_self]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp
    push_cast
    rw [show Icc 1 (n - 1) = (range n).erase 0 by ext i; simp; omega,
      sum_erase_eq_sub (mem_range.mpr (by omega)), Nat.cast_zero, zero_pow (by omega),
      sub_zero, ← Fin.sum_univ_eq_sum_range, ← hz]
    cases n with
    | zero => omega
    | succ m =>
      change ∑ x : ZMod (m + 1), (x.val : ZMod (m + 1)) ^ (m + 1 - 1) = _
      simp
  -- The involution k ↦ n - k turns the paired sum into twice the original sum.
  have hreflect : ∑ k ∈ Icc 1 (n - 1), ((n : ℤ) - k) ^ n =
      ∑ k ∈ Icc 1 (n - 1), (k : ℤ) ^ n := by
    refine sum_bij' (fun k _ => n - k) (fun k _ => n - k) ?_ ?_ ?_ ?_ ?_
    all_goals
      simp only [mem_Icc]
      intros
      first | omega | congr 1; omega
  have d := dvd_sum (s := Icc 1 (n - 1)) (fun k _ => pair_dvd ho (k : ℤ))
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hreflect, ← two_mul] at d
  apply ((Nat.coprime_two_right.mpr ho).pow_left 3).dvd_of_dvd_mul_left
  apply Int.natCast_dvd_natCast.mp
  push_cast
  apply (dvd_iff_dvd_of_dvd_sub d).mpr
  rw [pow_succ]
  exact mul_dvd_mul_left _ hs

theorem OMA.solution : type_of% @OMA.S_oeis_a316111.main := by
  intro b n hb hl
  obtain ⟨hn, hg⟩ := hl.1
  have hc : (b * (b ^ (n - 1) - 1)).Coprime n := by
    rw [Nat.mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact Nat.Coprime.symm hg
  obtain ⟨u, v⟩ := Nat.coprime_mul_iff_left.mp hc
  have anti (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : ¬ p - 1 ∣ n - 1 := by
    rintro ⟨j, hj⟩
    have h := (Nat.ModEq.pow_totient (u.of_dvd_right hd)).pow j
    rw [Nat.totient_prime hp, ← pow_mul, ← hj, one_pow] at h
    exact hp.coprime_iff_not_dvd.mp (v.symm.of_dvd_left hd) h.symm.dvd'
  have ho : Odd n := by
    by_contra he
    exact anti 2 Nat.prime_two (Nat.not_odd_iff_even.mp he).two_dvd (one_dvd _)
  exact ⟨⟨hn, cube_dvd hn (by omega) ho u v⟩, anti⟩
