import OMAReductions.R_oeis_a065515_R1

-- Credit: @MMexicann

open Finset OMA.S_oeis_a065515

namespace OMA.R_oeis_a065515_R1_H2_R2

-- The explicit lower estimate for the ordinary prime-counting function.
def H1 : Prop :=
  ∀ c : ℕ, 17 ≤ c → (c : ℝ) ≤ c.primeCounting * Real.log c

-- A short-interval Chebyshev bound with a fifth-power restriction on the excess.
def H2 : Prop :=
  ∀ s c d : ℕ, 17 ≤ c → c^3 < (s+1)^2 → s^2 < (c+1)^3 →
    5*d ≤ c → d^5 ≤ 5^5 * (c+1)^3 →
    2 * (∑ p ∈ (Ioc s (s+c+d)).filter Nat.Prime, Real.log p) ≤ 3 * (c : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a065515.R1.H2.R1.H1.lean#L17-L40 (via LTS Wiki)
theorem card_nonsq (R t : ℕ) (ht : t * t ≤ R) :
    ((Icc 2 R).filter (fun x => ¬ IsSquare x)).card ≤ R - t := by
  classical
  set Sq := (Icc 1 t).image (fun y => y * y) with hSq
  have hsub : Sq ⊆ Icc 1 R := by
    intro x hx
    simp only [hSq, mem_image, mem_Icc] at hx
    obtain ⟨y, ⟨hy1, hyt⟩, rfl⟩ := hx
    simp only [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), le_trans (Nat.mul_le_mul hyt hyt) ht⟩
  have hcard : Sq.card = t := by
    rw [hSq, card_image_of_injective _ (fun a b h => Nat.mul_self_inj.mp h)]
    simp
  have hf : (Icc 2 R).filter (fun x => ¬ IsSquare x) ⊆ Icc 1 R \ Sq := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    simp only [mem_sdiff, mem_Icc]
    refine ⟨⟨by omega, hx.1.2⟩, ?_⟩
    intro hm
    simp only [hSq, mem_image] at hm
    obtain ⟨y, _, hy⟩ := hm
    exact hx.2 ⟨y, hy.symm⟩
  calc _ ≤ (Icc 1 R \ Sq).card := card_le_card hf
    _ = R - t := by rw [card_sdiff_of_subset hsub, hcard]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a065515.R1.H2.R1.H1.lean#L42-L44 (via LTS Wiki)
theorem sq_mem (n y : ℕ) (hy : 1 ≤ y) (h : y ^ 2 ≤ n) :
    y ^ 2 ∈ (Icc 1 (Nat.sqrt n)).image (fun x => x ^ 2) := by
  refine mem_image.mpr ⟨y, mem_Icc.mpr ⟨hy, Nat.le_sqrt.mpr (by nlinarith)⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a065515.R1.H2.R1.H1.lean#L46-L115 (via LTS Wiki)
theorem cover (n c t : ℕ) (F : Finset ℕ) (hn : 1 ≤ n) (hc : n < (c + 1) ^ 3) (ht : t * t ≤ c)
    (hF : ∀ b k : ℕ, 2 ≤ b → 5 ≤ k → k % 2 = 1 → k % 3 ≠ 0 → (k = 5 → ¬ IsSquare b) →
      b ^ k ≤ n → b ^ k ∈ F) :
    OMA.S_oeis_a065515.A069623 n ≤ Nat.sqrt n + (c - t) + F.card := by
  classical
  set S1 := (Icc 1 (Nat.sqrt n)).image (fun x => x ^ 2) with hS1
  set S2 := ((Icc 2 c).filter (fun x => ¬ IsSquare x)).image (fun x => x ^ 3) with hS2
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ n ∧ OMA.S_oeis_a065515.IsPerfectPower m} ⊆
      ((S1 ∪ S2 ∪ F : Finset ℕ) : Set ℕ) := by
    rintro m ⟨hm1, hmn, hpp⟩
    simp only [coe_union, Set.mem_union, mem_coe]
    rcases hpp with rfl | ⟨b, k, hb, hk, rfl⟩
    · left; left
      have := sq_mem n 1 le_rfl (by simpa using hn)
      rwa [one_pow] at this
    · have hb1 : 1 ≤ b := by omega
      by_cases h2 : k % 2 = 0
      · left; left
        have hk2 : k = 2 * (k / 2) := by omega
        have e : b ^ k = (b ^ (k / 2)) ^ 2 := by rw [← pow_mul, mul_comm]; congr 1
        rw [e] at hmn ⊢
        exact sq_mem n _ (Nat.one_le_pow _ _ hb1) hmn
      by_cases h3 : k % 3 = 0
      · have e : b ^ k = (b ^ (k / 3)) ^ 3 := by
          rw [← pow_mul, mul_comm]; congr 1; omega
        have hx2 : 2 ≤ b ^ (k / 3) := le_trans hb (Nat.le_self_pow (by omega) b)
        by_cases hsq : IsSquare (b ^ (k / 3))
        · left; left
          obtain ⟨r, hr⟩ := hsq
          have e2 : b ^ k = (r ^ 3) ^ 2 := by rw [e, hr]; ring
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at hr; omega
            · exact h
          rw [e2] at hmn ⊢
          exact sq_mem n _ (Nat.one_le_pow _ _ hr1) hmn
        · left; right
          rw [e]
          refine mem_image.mpr ⟨b ^ (k / 3), mem_filter.mpr ⟨mem_Icc.mpr ⟨hx2, ?_⟩, hsq⟩, rfl⟩
          have hlt : (b ^ (k / 3)) ^ 3 < (c + 1) ^ 3 := by rw [← e]; omega
          have := lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt
          omega
      · have hk5 : 5 ≤ k := by omega
        by_cases h5 : k = 5 ∧ IsSquare b
        · left; left
          obtain ⟨hk5', r, hr⟩ := h5
          subst hk5'
          have e2 : b ^ 5 = (r ^ 5) ^ 2 := by rw [hr]; ring
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at hr; omega
            · exact h
          rw [e2] at hmn ⊢
          exact sq_mem n _ (Nat.one_le_pow _ _ hr1) hmn
        · right
          exact hF b k hb hk5 (by omega) h3 (fun h => fun hs => h5 ⟨h, hs⟩) hmn
  have h1 : S1.card ≤ Nat.sqrt n := by
    calc S1.card ≤ (Icc 1 (Nat.sqrt n)).card := card_image_le
      _ = Nat.sqrt n := by simp
  have h2 : S2.card ≤ c - t := by
    calc S2.card ≤ ((Icc 2 c).filter (fun x => ¬ IsSquare x)).card := card_image_le
      _ ≤ c - t := card_nonsq c t ht
  calc OMA.S_oeis_a065515.A069623 n
      ≤ ((S1 ∪ S2 ∪ F : Finset ℕ) : Set ℕ).ncard := by
        unfold OMA.S_oeis_a065515.A069623
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (S1 ∪ S2 ∪ F).card := Set.ncard_coe_finset _
    _ ≤ (S1 ∪ S2).card + F.card := card_union_le _ _
    _ ≤ S1.card + S2.card + F.card := by gcongr; exact card_union_le _ _
    _ ≤ Nat.sqrt n + (c - t) + F.card := by gcongr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a065515.R1.H2.R1.lean#L15-L24 (via LTS Wiki)
private lemma exists_cbrt (n : ℕ) : ∃ c : ℕ, c ^ 3 ≤ n ∧ n < (c + 1) ^ 3 := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ n ih =>
    obtain ⟨c, hc1, hc2⟩ := ih
    by_cases h : (c + 1) ^ 3 ≤ n + 1
    · refine ⟨c + 1, h, ?_⟩
      have hlt : (c + 1) ^ 3 < ((c + 1) + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      omega
    · exact ⟨c, by omega, by omega⟩


-- Removing two units of odd exponent divides the remaining size budget by four.
-- The two inequalities 5^5 ≤ 4^6 and 4(u+v) ≤ 5 max (4u) v
-- suffice for the geometric estimate, with no rounding of real powers.
lemma geometric (k n : ℕ) (f : ℕ → ℕ)
    (h : ∀ i < k, f i = 0 ∨ (f i + 1) ^ (5 + 2*i) ≤ n) :
    (∑ i ∈ range k, f i)^5 ≤ 5^5 * n := by
  induction k generalizing n f with
  | zero => simp
  | succ k ih =>
    have hfirst : f 0 ^ 5 ≤ n := by
      rcases h 0 (Nat.succ_pos k) with hz | he
      · simp [hz]
      · exact le_trans (Nat.pow_le_pow_left (Nat.le_succ _) 5) he
    let b := ∑ i ∈ range k, f (i+1)
    have hrest : b^5 ≤ 5^5 * (n/4) := by
      refine ih (n/4) (fun i => f (i+1)) ?_
      intro i hi
      rcases h (i+1) (Nat.succ_lt_succ hi) with hi0 | he
      · exact Or.inl hi0
      · by_cases hz : f (i+1) = 0
        · exact Or.inl hz
        right
        rw [show 5+2*(i+1) = (5+2*i)+2 by omega, pow_add] at he
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
          (le_trans (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (show 2 ≤ f (i+1) + 1 by omega) 2)) he)
    have hb : (max (4*f 0) b)^5 ≤ 4^5*n := by
      rcases le_total b (4*f 0) with hle | hle
      · rw [max_eq_left hle, mul_pow]
        exact Nat.mul_le_mul_left _ hfirst
      · rw [max_eq_right hle]
        norm_num at hrest ⊢
        omega
    rw [sum_range_succ']
    change (b + f 0)^5 ≤ 5^5 * n
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4^5)
    calc
      _ = (4 * (b + f 0))^5 := (mul_pow _ _ _).symm
      _ ≤ (5 * max (4*f 0) b)^5 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 5^5 * (4^5*n) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
      _ = _ := by ring

-- At most fifteen odd exponents occur below 3125 cubed.
-- The finite certificates use each block's largest input and smallest allowance.
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
lemma finite_upper (n c : ℕ) (hc : 1 ≤ c) (hu : c < 3125) (hn : n < (c+1)^3) :
    (∑ i ∈ range 15, ((Icc 2 (Nat.nthRoot (5+2*i) n)).filter
      (fun b => (5+2*i)%3 ≠ 0 ∧ (i ≠ 0 ∨ b ≠ 4))).card) ≤
      if c = 1 then 0 else Nat.sqrt c + (if c < 17 then c / 4 else c / 5) := by
  let T := fun N : ℕ => ∑ i ∈ range 15, ((Icc 2 (Nat.nthRoot (5+2*i) N)).filter
    (fun b => (5+2*i)%3 ≠ 0 ∧ (i ≠ 0 ∨ b ≠ 4))).card
  let E := fun y : ℕ => if y = 1 then 0 else Nat.sqrt y + (if y < 17 then y / 4 else y / 5)
  have band (lo hi : ℕ) (hlo : 1 ≤ lo) (hl : lo ≤ c) (hh : c ≤ hi) (hr : hi < 17 ∨ 17 ≤ lo)
      (cert : T ((hi+1)^3-1) ≤ E lo) : T n ≤ E c := by
    have hpow : (c+1)^3 ≤ (hi+1)^3 := Nat.pow_le_pow_left (Nat.succ_le_succ hh) 3
    have ht : n ≤ (hi+1)^3 - 1 := by omega
    refine le_trans ?_ (cert.trans ?_)
    · apply sum_le_sum
      intro i _
      apply card_le_card
      intro b hb
      simp only [mem_filter, mem_Icc, Nat.le_nthRoot_iff (by omega : 5+2*i ≠ 0)] at hb ⊢
      exact ⟨⟨hb.1.1, hb.1.2.trans ht⟩, hb.2⟩
    · have hrt := Nat.sqrt_le_sqrt hl
      unfold E
      split_ifs <;> omega
  change T n ≤ E c
  by_cases h0 : c ≤ 1
  · exact band 1 1 (by decide) (by omega) h0 (by decide) (by decide +kernel)
  by_cases h1 : c ≤ 4
  · exact band 2 4 (by decide) (by omega) h1 (by decide) (by decide +kernel)
  by_cases h2 : c ≤ 11
  · exact band 5 11 (by decide) (by omega) h2 (by decide) (by decide +kernel)
  by_cases h3 : c ≤ 16
  · exact band 12 16 (by decide) (by omega) h3 (by decide) (by decide +kernel)
  by_cases h4 : c ≤ 19
  · exact band 17 19 (by decide) (by omega) h4 (by decide) (by decide +kernel)
  by_cases h5 : c ≤ 24
  · exact band 20 24 (by decide) (by omega) h5 (by decide) (by decide +kernel)
  by_cases h6 : c ≤ 31
  · exact band 25 31 (by decide) (by omega) h6 (by decide) (by decide +kernel)
  by_cases h7 : c ≤ 37
  · exact band 32 37 (by decide) (by omega) h7 (by decide) (by decide +kernel)
  by_cases h8 : c ≤ 45
  · exact band 38 45 (by decide) (by omega) h8 (by decide) (by decide +kernel)
  by_cases h9 : c ≤ 53
  · exact band 46 53 (by decide) (by omega) h9 (by decide) (by decide +kernel)
  by_cases h10 : c ≤ 61
  · exact band 54 61 (by decide) (by omega) h10 (by decide) (by decide +kernel)
  by_cases h11 : c ≤ 70
  · exact band 62 70 (by decide) (by omega) h11 (by decide) (by decide +kernel)
  by_cases h12 : c ≤ 90
  · exact band 71 90 (by decide) (by omega) h12 (by decide) (by decide +kernel)
  by_cases h13 : c ≤ 122
  · exact band 91 122 (by decide) (by omega) h13 (by decide) (by decide +kernel)
  by_cases h14 : c ≤ 185
  · exact band 123 185 (by decide) (by omega) h14 (by decide) (by decide +kernel)
  by_cases h15 : c ≤ 338
  · exact band 186 338 (by decide) (by omega) h15 (by decide) (by decide +kernel)
  by_cases h16 : c ≤ 848
  · exact band 339 848 (by decide) (by omega) h16 (by decide) (by decide +kernel)
  exact band 849 3124 (by decide) (by omega) (by omega) (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma small_primes : ∀ c ∈ Icc 1 16, ∀ s ∈ Icc (Nat.sqrt (c^3)) (Nat.sqrt ((c+1)^3 - 1)),
    Nat.primeCounting (s + (if c = 1 then 0 else c+c/4)) ≤
      Nat.primeCounting s + Nat.primeCounting c := by
  decide +kernel


set_option maxHeartbeats 1000000 in
lemma power_bound {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hu : n < (c+1)^3) :
    (c < 17 → A069623 n ≤ Nat.sqrt n + (if c = 1 then 0 else c+c/4)) ∧
    (17 ≤ c → ∃ d : ℕ, 5*d ≤ c ∧ d^5 ≤ 5^5 * (c+1)^3 ∧
      A069623 n ≤ Nat.sqrt n + c + d) := by
  let k := if c < 3125 then 15 else n+1
  let B := fun i : ℕ => (Icc 2 (Nat.nthRoot (5+2*i) n)).filter
    (fun b => (5+2*i)%3 ≠ 0 ∧ (i ≠ 0 ∨ b ≠ 4))
  let T := ∑ i ∈ range k, (B i).card
  let F := (range k).biUnion (fun i => (B i).image (fun b => b ^ (5+2*i)))
  have hcard : F.card ≤ T :=
    card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have hcount : A069623 n ≤ Nat.sqrt n + (c - Nat.sqrt c) + T := by
    refine le_trans (cover n c (Nat.sqrt c) F hn hu (Nat.sqrt_le c) ?_)
      (Nat.add_le_add_left hcard _)
    intro b e hb he hodd hthree hfifth hbn
    let i := (e-5)/2
    have hei : e = 5+2*i := by unfold i; omega
    have h2 : 2^e ≤ n := (Nat.pow_le_pow_left hb e).trans hbn
    have hi : i < k := by
      unfold k
      split
      · next hsmall =>
        by_contra! hbig
        have hmin := (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show 35 ≤ e by omega)).trans h2
        have hmax := hu.trans_le (Nat.pow_le_pow_left (show c+1 ≤ 3125 by omega) 3)
        exact (by decide : ¬ 2^35 < (3125 : ℕ)^3) (hmin.trans_lt hmax)
      · have hlt : e < 2^e := Nat.lt_two_pow_self
        omega
    refine mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_image.mpr ⟨b, ?_, by rw [hei]⟩⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,
      (Nat.le_nthRoot_iff (by omega : 5+2*i ≠ 0)).mpr (by rwa [← hei])⟩, ?_, ?_⟩
    · rwa [← hei]
    · by_cases hi0 : i = 0
      · right
        intro hb4
        exact hfifth (by omega) ⟨2, hb4⟩
      · exact Or.inl hi0
  have hgeom : T^5 ≤ 5^5*n := by
    refine geometric k n (fun i => (B i).card) ?_
    intro i _
    by_cases hz : (B i).card = 0
    · exact Or.inl hz
    · right
      apply (Nat.le_nthRoot_iff (by omega : 5+2*i ≠ 0)).mp
      have h := card_le_card (show B i ⊆ Icc 2 (Nat.nthRoot (5+2*i) n) from filter_subset _ _)
      rw [Nat.card_Icc] at h
      omega
  have hfinite (hsmall : c < 3125) :
      T ≤ if c = 1 then 0 else Nat.sqrt c + (if c < 17 then c / 4 else c / 5) := by
    unfold T k
    rw [ite_eq_left hsmall]
    exact finite_upper n c hc hsmall hu
  have hsqrt := Nat.sqrt_le_self c
  constructor
  · intro hsmall
    have h := hfinite (by omega)
    by_cases h1 : c = 1
    · subst c
      norm_num at h hcount ⊢
      omega
    · simp only [ite_eq_right h1, ite_eq_left hsmall] at h ⊢
      omega
  · intro hlarge
    let d := T - Nat.sqrt c
    refine ⟨d, ?_, (Nat.pow_le_pow_left (Nat.sub_le _ _) 5).trans
      (hgeom.trans (Nat.mul_le_mul_left _ hu.le)), ?_⟩
    · by_cases hsmall : c < 3125
      · have h := hfinite hsmall
        simp only [ite_eq_right (by omega : c ≠ 1), ite_eq_right (not_lt.mpr hlarge)] at h
        unfold d
        omega
      · have hx : (5*T)^5 < (c+1)^5 := by
          calc
            _ = 5^5 * T^5 := mul_pow _ _ _
            _ ≤ 5^5 * (5^5 * n) := Nat.mul_le_mul_left _ hgeom
            _ = 3125^2 * n := by ring
            _ < 3125^2 * (c+1)^3 := Nat.mul_lt_mul_of_pos_left hu (by decide)
            _ ≤ (c+1)^2 * (c+1)^3 := Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (by omega : 3125 ≤ c+1) _)
            _ = _ := by ring
        have := lt_of_pow_lt_pow_left₀ 5 (by positivity) hx
        unfold d
        omega
    · unfold d
      omega

lemma prime_interval (h1 : H1) (h2 : H2) {s c d : ℕ}
    (hc : 17 ≤ c) (hlo : c^3 < (s+1)^2) (hhi : s^2 < (c+1)^3)
    (hd : 5*d ≤ c) (hd5 : d^5 ≤ 5^5*(c+1)^3) :
    Nat.primeCounting (s+c+d) ≤ Nat.primeCounting s + Nat.primeCounting c := by
  let P := (Ioc s (s+c+d)).filter Nat.Prime
  have hc' : 1 < c := by omega
  have hlog : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc')
  have hweight : (∑ _p ∈ P, 3 * Real.log c) ≤ ∑ p ∈ P, 2 * Real.log p := by
    refine sum_le_sum ?_
    intro p hp
    have hsp := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hl : c^3 ≤ p^2 := hlo.le.trans (Nat.pow_le_pow_left hsp 2)
    have hl' : (c : ℝ)^3 ≤ (p : ℝ)^2 := by exact_mod_cast hl
    have hp0 : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
    have h := Real.log_le_log (pow_pos hp0 _) hl'
    rw [Real.log_pow, Real.log_pow] at h
    norm_num at h
    exact h
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hweight
  have ht : 2 * (∑ p ∈ P, Real.log p) ≤ 3 * (c : ℝ) := h2 s c d hc hlo hhi hd hd5
  have hcard : (P.card : ℝ) ≤ c.primeCounting := by
    apply le_of_mul_le_mul_right _ hlog
    linarith only [h1 c hc, ht, hweight]
  have hcard' : P.card ≤ c.primeCounting := by exact_mod_cast hcard
  have hsub : (s+c+d).primesLE ⊆ s.primesLE ∪ P := by
    intro p hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    rcases le_or_gt p s with h | h
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, hle⟩, hprime⟩)
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting s]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hcard' _))

theorem main : H1 → H2 → OMA.R_oeis_a065515_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨c, hc, hu⟩ := exists_cbrt n
  have hc1 : 1 ≤ c := by
    by_contra! h
    have : c = 0 := by omega
    subst c
    norm_num at hu
    omega
  refine ⟨Nat.sqrt n, c, Nat.sqrt_le' _, hc, ?_⟩
  have hcount := power_bound hn hc1 hu
  by_cases hsmall : c < 17
  · have hmem : Nat.sqrt n ∈ Icc (Nat.sqrt (c^3)) (Nat.sqrt ((c+1)^3 - 1)) :=
      mem_Icc.mpr ⟨Nat.sqrt_le_sqrt hc, Nat.sqrt_le_sqrt (by omega)⟩
    exact (Nat.monotone_primeCounting (hcount.1 hsmall)).trans
      (small_primes c (mem_Icc.mpr ⟨hc1, by omega⟩) _ hmem)
  · obtain ⟨d, hd, hd5, hb⟩ := hcount.2 (by omega)
    have hlo : c^3 < (Nat.sqrt n + 1)^2 := hc.trans_lt
      (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))
    exact (Nat.monotone_primeCounting hb).trans
      (prime_interval h1 h2 (by omega) hlo ((Nat.sqrt_le' n).trans_lt hu) hd hd5)

end OMA.R_oeis_a065515_R1_H2_R2
