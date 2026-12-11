import OMAStatements.S_oeis_a350905

-- Shorter disproof by @MMexicann. The seed m and construction are from @minilozio.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a350905.lean#L14-L17 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a350905.lean#L20-L27 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a350905.lean#L29-L80 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a350905.lean#L84-L87 (via LTS Wiki)

private lemma counter (H : type_of% @OMA.S_oeis_a350905.main) (m M : ℕ) (hm : 8 ≤ m)
    (hM : M = 4 * m * (m - 1)) (h : (3 : ZMod M) ^ m = 1)
    (hp : (3 : ZMod 1601) ^ m + 1 = 0) : False := by
  have h1 (n : ℕ) : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (3 ^ m - 1) M).1 (by
    rw [Nat.cast_sub (h1 m)]; push_cast; rw [h, sub_self])
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * (m * (m - 1) * c) := ⟨_, rfl⟩
  have haL : 3 ^ m = 2 * L + 1 := by
    have := h1 m
    rw [hM] at hc
    rw [hL]
    linarith [Nat.sub_add_cancel this]
  obtain ⟨w, hw⟩ := Odd.pow (n := m - 1) (by decide : Odd 3)
  have hpw : 3 ^ m = 3 ^ (m - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hLw : L = 3 * w + 1 := by omega
  have d1 : (L + 1) * L ∣ 3 ^ L - 1 := by
    have := Nat.pow_sub_one_dvd_pow_sub_one (x := 3) (m := 2 * m) (k := L)
      ⟨(m - 1) * c, by rw [hL]; ring⟩
    rw [mul_comm 2 m, pow_mul, haL, show (2 * L + 1) ^ 2 - 1 = 4 * ((L + 1) * L) from
        Nat.sub_eq_of_eq_add (by ring)] at this
    exact (Dvd.intro_left 4 rfl).trans this
  have d2 : w ∣ 3 ^ L - 1 := by
    have := Nat.pow_sub_one_dvd_pow_sub_one (x := 3) (m := m - 1) (k := L)
      ⟨2 * m * c, by rw [hL]; ring⟩
    rw [hw, Nat.add_sub_cancel] at this
    exact (Dvd.intro_left 2 rfl).trans this
  have hodd : Odd w := ⟨w / 2, by rw [hL] at hLw; omega⟩
  have cLw : Nat.Coprime L w := by
    rw [hLw, add_comm]
    exact (Nat.coprime_add_mul_right_left 1 w 3).mpr (Nat.coprime_one_left w)
  have cKw : Nat.Coprime (L + 1) w := by
    rw [show L + 1 = 2 + 3 * w by omega]
    exact (Nat.coprime_add_mul_right_left 2 w 3).mpr (Nat.coprime_two_left.mpr hodd)
  have db := (cKw.mul_left cLw).mul_dvd_of_dvd_of_dvd d1 d2
  have e : 6 * (L + 1).choose 3 = (L + 1) * L * w * 3 := by
    change Nat.factorial 3 * _ = _
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    simp [Nat.descFactorial_succ, show L - 1 = 3 * w by omega]
    ring
  have d : 6 * (L + 1).choose 3 ∣ 3 ^ (L + 1) - 3 := by
    rw [e, pow_succ, ← Nat.sub_one_mul]
    exact Nat.mul_dvd_mul_right db 3
  have ch (c n : ℕ) (u : 6 * c ∣ n) : c ∣ n.choose 2 ∧ c ∣ (n + 1).choose 3 := by
    have b : 3 * c ∣ n.choose 2 := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [← mul_assoc]
      change 6 * c ∣ Nat.factorial 2 * _
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      simpa [Nat.descFactorial_succ] using dvd_mul_of_dvd_right u (n - 1)
    refine ⟨(dvd_mul_left ..).trans b, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) ?_⟩
    rw [mul_comm 3 ((n + 1).choose 3), ← Nat.add_one_mul_choose_eq n 2]
    exact dvd_mul_of_dvd_right b _
  obtain ⟨a, b⟩ := ch _ _ d
  rw [show 3 ^ (L + 1) - 3 + 1 = 3 ^ (L + 1) - 2 by
    rw [pow_succ]; have := h1 L; omega] at b
  -- The second modular certificate supplies a fixed proper divisor of L + 1.
  have dv : 1601 ∣ L + 1 := by
    apply (show Nat.Coprime 1601 2 by decide).dvd_of_dvd_mul_left
    rw [show 2 * (L + 1) = 3 ^ m + 1 by omega, ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hp
  have := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  exact Nat.not_prime_of_dvd_of_lt dv (by decide) (by omega) (H _ (by omega) a b)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350905.main) := fun H =>
  counter H 1064655718296975200 4533967194009792850367703004472259200
    (by decide) (by decide) (by reduce_mod_char) (by reduce_mod_char)
