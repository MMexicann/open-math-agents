import OMAReductions.R_mo_507228_R2
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @MMexicann
-- Three further quadratic obstructions to the absence of a representation.
-- An odd factor of L^2 - 2 gives a lattice point of norm p and a triple
-- with first term 2t. Taking L = 2(n ± 3) moves that term to an endpoint.

namespace OMA.R_mo_507228_R2_H2_R1

open OMA.S_mo_507228

/-- Exceptional even inputs. The fourth prime is the odd part of n² - 2. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n % 2 = 0 →
    ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime →
    (n^2+3).Prime → ((n^2-2)/2).Prime →
    (2*(n-3)^2-1).Prime → (2*(n+3)^2-1).Prime → sumWithProduct 3 n

/-- Exceptional odd inputs. Here n² - 2 itself has to be prime. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, M ≤ n → n % 2 = 1 →
    ((n-2)^2+(n-2)+1).Prime → ((n+1)^2+(n+1)+1).Prime →
    ((n/2)^2+n/2+1).Prime → (n^2-2).Prime →
    (2*(n-3)^2-1).Prime → (2*(n+3)^2-1).Prime → sumWithProduct 3 n

lemma small_odd_factor {a : ℕ} (ha : 2 ≤ a) (ho : a % 2 = 1) (hc : ¬ a.Prime) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ^ 2 ≤ a ∧ p ∣ a := by
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd a
  refine ⟨a.minFac, hp, ?_, ?_, hd⟩
  · have hne : a.minFac ≠ 2 := by
      intro he
      rw [he] at hd
      omega
    have := hp.two_le
    omega
  · rw [Nat.pow_two]
    exact (Nat.le_div_iff_mul_le hp.pos).mp (Nat.minFac_le_div (by omega) hc)

lemma small_center {n : ℕ} (hn : 32 ≤ n)
    (h : ¬ (if n % 2 = 0 then (n^2-2)/2 else n^2-2).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (p : ℤ) ≤ n ∧ (p : ℤ) ∣ (n : ℤ)^2 - 2 := by
  let a := if n % 2 = 0 then (n^2-2)/2 else n^2-2
  have hs : 32^2 ≤ n^2 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mpr hn
  have ha : 2 ≤ a := by unfold a; split <;> omega
  have haux : a % 2 = 1 ∧ a ∣ n^2-2 := by
    unfold a
    split
    · rename_i he
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero he
      have h4 : n^2 % 4 = 0 := by
        rw [hk, Nat.mul_pow]
        exact Nat.mul_mod_right 4 (k^2)
      exact ⟨by omega, 2, by omega⟩
    · have h2 : n^2 % 2 = 1 := by
        rw [Nat.pow_two, Nat.mul_mod, show n % 2 = 1 by omega]
      exact ⟨by omega, dvd_refl _⟩
  obtain ⟨ho, hdiv⟩ := haux
  obtain ⟨p, hp, hgt, hsq, hd⟩ := small_odd_factor ha ho h
  have hle : a ≤ n^2 := by unfold a; split <;> omega
  have hpn := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (hsq.trans hle)
  refine ⟨p, hp, hgt, Int.ofNat_le.mpr hpn, ?_⟩
  have hcast := Int.natCast_dvd_natCast.mpr (hd.trans hdiv)
  rw [Int.ofNat_sub (by omega : 2 ≤ n^2)] at hcast
  exact hcast

lemma small_side {m : ℕ} (hm : 32 ≤ m) (h : ¬ (2*m^2-1).Prime) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ (p : ℤ) ≤ 2*(m : ℤ) ∧ (p : ℤ) ∣ (2*(m : ℤ))^2 - 2 ∧
      2*(p : ℤ)^2 ≤ (2*(m : ℤ))^2 := by
  have hs : 32^2 ≤ m^2 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mpr hm
  obtain ⟨p, hp, hgt, hsq, hd⟩ :=
    small_odd_factor (a := 2*m^2-1) (by omega) (by omega) h
  have hs2 : (2*m)^2 = 4*m^2 := Nat.mul_pow 2 m 2
  have hpm : p ≤ 2*m := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have hbound : 2*p^2 ≤ (2*m)^2 := by omega
  refine ⟨p, hp, hgt, Int.ofNat_le.mpr hpm, ?_, Int.ofNat_le.mpr hbound⟩
  have hd' : p ∣ (2*m)^2-2 := by
    rw [show (2*m)^2-2 = 2*(2*m^2-1) by omega]
    exact Nat.dvd_mul_left_of_dvd hd 2
  have hcast := Int.natCast_dvd_natCast.mpr hd'
  rw [Int.ofNat_sub (by omega : 2 ≤ (2*m)^2)] at hcast
  exact hcast

-- A square equal to twice a square descends by (x,y) ↦ (2y−x,x−y).
lemma double_square_zero {x y : ℤ} (he : x^2 = 2*y^2) : x = 0 ∧ y = 0 := by
  have descend : ∀ k : ℕ, ∀ u v : ℤ, 0 ≤ u → 0 ≤ v → v ≤ k → u^2 = 2*v^2 → v = 0 := by
    intro k
    induction k with
    | zero => intro u v hu hv hk h; omega
    | succ k ih =>
      intro u v hu hv hk h
      by_contra hv0
      have hv2 := sq_pos_of_ne_zero hv0
      have h1 : v < u := by
        by_contra! hle
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hv hu)]
      have h2 : u < 2*v := by
        by_contra! hle
        nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ u+2*v by omega)]
      have := ih (2*v-u) (u-v) (by omega) (by omega) (by omega) (by nlinarith)
      omega
  have hy : |y| = 0 := descend (|y|.toNat) |x| |y| (abs_nonneg x) (abs_nonneg y)
    (by omega) (by simpa only [sq_abs] using he)
  have hy0 := abs_eq_zero.mp hy
  refine ⟨?_, hy0⟩
  rw [hy0] at he
  by_contra hx0
  nlinarith [sq_pos_of_ne_zero hx0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/reductions/mo-507228.R2.lean#L46-L100 (via LTS Wiki)
-- Adapt the square-box pigeonhole argument to the indefinite norm x²−2y².
lemma norm_pair {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (L : ℤ) (hd : (p : ℤ) ∣ L^2 - 2) :
    ∃ a b : ℤ, 0 < b ∧ 2*b < a ∧ a^2 - 2*b^2 = (p : ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  have hsq : s*s < p := by
    have hs : s*s ≤ p := Nat.sqrt_le p
    by_contra! ht
    have eq : p = s*s := by omega
    rcases (Nat.dvd_prime hp).mp (show s ∣ p from ⟨s, eq⟩) with h | h
    · rw [h] at eq; omega
    · rw [h] at eq; nlinarith
  let f : Fin (s+1) × Fin (s+1) → ZMod p := fun z => z.1.val - (L : ZMod p)*z.2.val
  have card : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [s, Fintype.card_prod, ZMod.card] using Nat.lt_succ_sqrt p
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx : -(s:ℤ) ≤ x ∧ x ≤ (s:ℤ) := by dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : -(s:ℤ) ≤ y ∧ y ≤ (s:ℤ) := by dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hne : x^2 ≠ 2*y^2 := by
    intro eq
    have h := double_square_zero eq
    apply hab
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at h <;> omega
  have hcast : (x : ZMod p) = (L : ZMod p)*(y : ZMod p) := by
    dsimp [f] at he; dsimp [x,y]; push_cast; linear_combination he
  have hmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  push_cast at hmod
  have hdxy : (p:ℤ) ∣ x^2 - 2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [hcast]; linear_combination (y : ZMod p)^2 * hmod
  have hs : (s:ℤ)*s < (p:ℤ) := by exact_mod_cast hsq
  have xx : x^2 < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ (s:ℤ)+x by omega) (show 0 ≤ (s:ℤ)-x by omega)]
  have yy : y^2 < (p:ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ (s:ℤ)+y by omega) (show 0 ≤ (s:ℤ)-y by omega)]
  obtain ⟨q,hq⟩ := hdxy
  have pp : (0:ℤ)<p := by omega
  have qlt : q < 1 := by
    by_contra! h
    nlinarith [mul_nonneg pp.le (show 0 ≤ q-1 by omega), sq_nonneg y]
  have qgt : -2 < q := by
    by_contra! h
    nlinarith [mul_nonneg pp.le (show 0 ≤ -2-q by omega), sq_nonneg x]
  have qn : q ≠ 0 := by intro h; rw [h,mul_zero] at hq; exact hne (sub_eq_zero.mp hq)
  rw [show q = -1 by omega] at hq
  have hx0 : x ≠ 0 := by
    intro h
    rw [h] at hq
    have oddp := hp.eq_two_or_odd
    have heq : (p:ℤ) = 2*y^2 := by linarith
    omega
  have hyx : |x| < |y| := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg x) (abs_nonneg y))
    nlinarith [sq_abs x, sq_abs y]
  refine ⟨2 * |y| - |x|, |y| - |x|, by linarith, by linarith [abs_pos.mpr hx0], ?_⟩
  nlinarith [sq_abs x, sq_abs y]

/-- The two small exceptions to the lower bound on the center are ruled out
by the size of the norm and by the lower bound on L. -/
lemma transfer_lower {P L a b k s : ℤ} (hL : 32 ≤ L) (hp : 2 < P) (hpL : P ≤ L)
    (hb : 0 < b) (ha : 2 * b < a) (hnorm : a^2 - 2*b^2 = P)
    (hs : s = 1 ∨ s = -1) (hk : b * L - s * a = P * k) :
    3 ≤ 2 * (a - 2*b) * k + s ∧ (2 * P^2 ≤ L^2 → 5 ≤ 2 * (a - 2*b) * k + s) := by
  have ha0 : 0 < a := by omega
  have hL0 : 0 ≤ L := by omega
  have hp0 : 0 ≤ P := by omega
  have ha2 : a^2 < 2 * P := by
    have h := (sq_lt_sq₀ (by omega : (0 : ℤ) ≤ 2*b) ha0.le).mpr ha
    nlinarith only [hnorm, h]
  have hap : a < P := by
    apply (sq_lt_sq₀ ha0.le (by omega : 0 ≤ P)).mp
    nlinarith only [ha2, hp, hp0]
  have hBL : L ≤ b * L := by
    nlinarith only [show 1 ≤ b by omega, hL0]
  have hsa : s * a ≤ a := by rcases hs with rfl | rfl <;> omega
  have hk1 : 1 ≤ k := by
    by_contra! h
    have hh : k ≤ 0 := by omega
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ P) hh
    omega
  have hD : 1 ≤ a - 2*b := by omega
  have hDk : k ≤ (a - 2*b) * k := by
    nlinarith only [hD, show 0 ≤ k by omega]
  constructor
  · by_cases h : s = 1
    · nlinarith only [h, hk1, hDk]
    have hs' : s = -1 := by omega
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k = 1 := by omega
      rw [he, hs'] at hk
      omega
    nlinarith only [hs', hk2, hDk]
  · intro hsize
    have hP4 : 4 * P < 3 * L := by
      apply (sq_lt_sq₀ (by omega : 0 ≤ 4 * P) (by omega : 0 ≤ 3 * L)).mp
      nlinarith only [hsize, hL]
    have ha4 : 4 * a < L := by
      apply (sq_lt_sq₀ (by omega : 0 ≤ 4 * a) (by omega : 0 ≤ L)).mp
      nlinarith only [ha2, hpL, hL, hL0]
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k = 1 := by omega
      rw [he, mul_one] at hk
      omega
    by_cases h3 : 3 ≤ k
    · have hsm : -1 ≤ s := by omega
      nlinarith only [h3, hDk, hsm]
    have he : k = 2 := by omega
    rw [he] at hk ⊢
    by_contra! h
    have had : a = 2*b+1 := by omega
    have hs' : s = -1 := by omega
    rw [hs'] at hk
    have hb2 : b ≤ 2 := by
      by_contra! hc
      have : 3 * L ≤ b * L := by nlinarith only [show 3 ≤ b by omega, hL0]
      omega
    rw [had] at hnorm
    nlinarith only [hb2, hb, hnorm, had, hk, hBL, hL]

/-- A balanced norm factor of L²−2 produces a triple in which one factor
is twice the middle consecutive integer. -/
lemma norm_transfer {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {L a b : ℤ} (hL : 32 ≤ L) (hpL : (p : ℤ) ≤ L)
    (hd : (p : ℤ) ∣ L^2 - 2) (hb : 0 < b) (ha : 2*b < a)
    (hnorm : a^2 - 2*b^2 = (p : ℤ)) :
    ∃ t y z : ℤ, 3 ≤ t ∧ Odd t ∧ 0 < y ∧ 0 < z ∧ Even z ∧
      L = 2*t+y+z ∧ 2*y*z = t^2-1 ∧ (2*(p : ℤ)^2 ≤ L^2 → 5 ≤ t) := by
  have hprod : (p : ℤ) ∣ (b * L - a) * (b * L + a) := by
    obtain ⟨q, hq⟩ := hd
    refine ⟨b^2 * q - 1, ?_⟩
    linear_combination b^2 * hq - hnorm
  obtain ⟨s, hs, k, hk⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (p : ℤ) ∣ b * L - s * a := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  let D := a - 2*b
  let t := 2 * D * k + s
  let z := 2 * b * k
  let y := L - 2 * t - z
  have ht : 3 ≤ t ∧ (2 * (p : ℤ)^2 ≤ L^2 → 5 ≤ t) :=
    transfer_lower hL (by omega) hpL hb ha hnorm hs hk
  have hodd : Odd t := by
    dsimp [t]
    rcases hs with h | h
    · exact ⟨D*k, by rw [h]; ring⟩
    · exact ⟨D*k-1, by rw [h]; ring⟩
  have hD : 0 < D := by dsimp [D]; omega
  have hsm : s ≤ 1 := by omega
  have hsp : -1 ≤ s := by omega
  have hdk : 0 < D * k := by
    dsimp [t] at ht
    nlinarith only [ht.1, hsm]
  have hk0 := pos_of_mul_pos_right hdk hD.le
  have hds : 0 < D * k + s := by
    dsimp [t] at ht
    nlinarith only [ht.1, hsp]
  have hy : b * y = D * (D*k + s) := by
    dsimp [y, z, t, D]
    linear_combination hk - k * hnorm
  have hby : 0 < b*y := by
    rw [hy]
    exact mul_pos hD hds
  have hy0 : 0 < y := pos_of_mul_pos_right hby hb.le
  have hz0 : 0 < z := mul_pos (mul_pos (by decide) hb) hk0
  refine ⟨t, y, z, ht.1, hodd, hy0, hz0, ⟨b*k, by dsimp [z]; ring⟩, ?_, ?_, ht.2⟩
  · dsimp [y]
    ring
  · have hs2 : s^2 = 1 := by rcases hs with rfl | rfl <;> decide
    dsimp [z, t]
    linear_combination 4 * k * hy - hs2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/317c7a7310261128795f9c9230a157c483598229/reductions/mo-507228.R2.lean#L154-L163 (via LTS Wiki)
private lemma triple {n r x y z : ℤ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (hs : x+y+z=n) (hp : x*y*z=r*(r+1)*(r+2)) :
    sumWithProduct 3 n.toNat := by
  refine ⟨r.toNat,by omega,![x.toNat,y.toNat,z.toNat],?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> omega
  · simp [Fin.sum_univ_succ]; omega
  · simp [Fin.prod_univ_succ]
    zify
    simp [le_of_lt,hr,hx,hy,hz]
    nlinarith

lemma from_center {n : ℕ} (hn : 32 ≤ n)
    (h : ¬ (if n % 2 = 0 then (n^2-2)/2 else n^2-2).Prime) :
    sumWithProduct 3 n := by
  obtain ⟨p, hp, hp2, hle, hd⟩ := small_center hn h
  obtain ⟨a, b, hb, ha, hnorm⟩ := norm_pair hp hp2 n hd
  obtain ⟨t, y, z, ht, _, hy, hz, _, hsum, hprod, _⟩ :=
    norm_transfer hp hp2 (by omega) hle hd hb ha hnorm
  refine triple (n := n) (r := t-1) (x := 2*t) (by omega) (by omega) hy hz hsum.symm ?_
  linear_combination t * hprod

lemma from_side {n m : ℕ} (hm : 32 ≤ m) (hs : m = n+3 ∨ n = m+3)
    (h : ¬ (2*m^2-1).Prime) : sumWithProduct 3 n := by
  obtain ⟨p, hp, hp2, hle, hd, hsquare⟩ := small_side hm h
  obtain ⟨a, b, hb, ha, hnorm⟩ := norm_pair hp hp2 (2*(m : ℤ)) hd
  obtain ⟨t, y, z, _, hodd, hy, hz, heven, hsum, hprod, hbig⟩ :=
    norm_transfer hp hp2 (by omega) hle hd hb ha hnorm
  have ht := hbig hsquare
  obtain ⟨l, hl⟩ := hodd
  obtain ⟨v, hv⟩ := heven
  obtain ⟨u, hu⟩ : ∃ u : ℤ, y = 2*u := ⟨(m : ℤ) - t - v, by omega⟩
  have huv : 2*u*v = l*(l+1) := by
    rw [hu, hv, hl] at hprod
    nlinarith only [hprod]
  rcases hs with hs | hs
  · refine triple (n := n) (r := l-1) (x := t-3) (y := u) (z := v)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [hl]
    linear_combination (l-1) * huv
  · refine triple (n := n) (r := l) (x := t+3) (y := u) (z := v)
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
    rw [hl]
    linear_combination (l+2) * huv

theorem main : H1 → H2 → OMA.R_mo_507228_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 35 (max A B), ?_⟩
  rintro n hn ⟨hp, hq, hr⟩
  by_cases hc : (if n % 2 = 0 then (n^2-2)/2 else n^2-2).Prime
  · by_cases hl : (2*(n-3)^2-1).Prime
    · by_cases hu : (2*(n+3)^2-1).Prime
      · by_cases h : n % 2 = 0
        · rw [if_pos h] at hr hc
          exact hA n (by omega) h hp hq hr hc hl hu
        · rw [if_neg h] at hr hc
          exact hB n (by omega) (by omega) hp hq hr hc hl hu
      · exact from_side (m := n+3) (by omega) (.inl rfl) hu
    · exact from_side (m := n-3) (by omega) (.inr (by omega)) hl
  · exact from_center (by omega) hc

end OMA.R_mo_507228_R2_H2_R1
