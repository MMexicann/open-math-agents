import OMAReductions.R_oeis_a155904_R2

-- Credit: @MMexicann

/-!
A cube-root sieve for Sun's A155904 conjecture.

Write n = m − 2^x − 5·2^y, keeping n > m/8. First we prove a lower bound for
the number of exponent pairs avoiding 3, 5 and 7, by exhibiting a survivor
in every complete 2 × 5 cell of an inner rectangle. H1 asks for a lower
bound after continuing the sieve to the cube root of m.

Every surviving composite factors as q·r with primes q ≤ r. Count such
pairs of exponents on either side of two cuts, q^5 ≤ r^3 and q^6 ≤ r^5.
The two cuts place the smaller factor at n^(3/8) and n^(5/11).
H2 bounds the sum of the two lower counts, H3 the sum of the two upper
counts. Neither bound alone excludes an entirely composite population.
Together the two tallies charge every composite twice. The claimed bounds
leave at least one twentieth of the survivors prime.
-/

open Finset
open scoped Classical
namespace OMA.R_oeis_a155904_R2_H2_R1

/-- Lower bound for the cube-root sieve relative to the small-prime sieve. -/
def H1 : Prop :=
  ∀ m : ℕ, 100001 < m → Odd m →
  let L := Nat.log 2 m
  let s := fun z : ℕ × ℕ => 2 ^ z.1 + 5 * 2 ^ z.2
  let D := (Icc 1 L ×ˢ Icc 1 L).filter fun z => m < 8 * (m - s z)
  let W := D.filter fun z =>
    m % 3 ≠ s z % 3 ∧ m % 5 ≠ s z % 5 ∧ m % 7 ≠ s z % 7
  let R := D.filter fun z => m < (m - s z).minFac ^ 3
  W.card ≤ L * R.card

/-- Bilinear upper bound on the side of smaller first factors. -/
def H2 : Prop :=
  ∀ m : ℕ, 100001 < m → Odd m →
  let L := Nat.log 2 m
  let s := fun z : ℕ × ℕ => 2 ^ z.1 + 5 * 2 ^ z.2
  let D := (Icc 1 L ×ˢ Icc 1 L).filter fun z => m < 8 * (m - s z)
  let R := D.filter fun z => m < (m - s z).minFac ^ 3
  let B := fun P : ℕ → ℕ → Prop =>
    (D.filter fun z => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q ^ 3 ∧
      m - s z = q * r ∧ P q r).card
  20 * (B (fun q r => q ^ 5 ≤ r ^ 3) + B (fun q r => q ^ 6 ≤ r ^ 5)) ≤ 19 * R.card

/-- Bilinear upper bound on the side of more balanced factors. -/
def H3 : Prop :=
  ∀ m : ℕ, 100001 < m → Odd m →
  let L := Nat.log 2 m
  let s := fun z : ℕ × ℕ => 2 ^ z.1 + 5 * 2 ^ z.2
  let D := (Icc 1 L ×ˢ Icc 1 L).filter fun z => m < 8 * (m - s z)
  let R := D.filter fun z => m < (m - s z).minFac ^ 3
  let B := fun P : ℕ → ℕ → Prop =>
    (D.filter fun z => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q ^ 3 ∧
      m - s z = q * r ∧ P q r).card
  20 * (B (fun q r => r ^ 3 < q ^ 5) + B (fun q r => r ^ 5 < q ^ 6)) ≤ 19 * R.card

/-- Pick x to avoid 5. Pick y to avoid 7, then shift y by 3 if necessary
to avoid 3, keeping both previous exclusions. -/
lemma cell (m : ℕ) (u : ℕ × ℕ) :
    ∃ z : ℕ × ℕ, 2 * u.1 < z.1 ∧ z.1 ≤ 2 * u.1 + 2 ∧
      5 * u.2 < z.2 ∧ z.2 ≤ 5 * u.2 + 5 ∧
      m % 3 ≠ (2 ^ z.1 + 5 * 2 ^ z.2) % 3 ∧
      m % 5 ≠ (2 ^ z.1 + 5 * 2 ^ z.2) % 5 ∧
      m % 7 ≠ (2 ^ z.1 + 5 * 2 ^ z.2) % 7 := by
  have nz {p : ℕ} (hp : p.Prime) (h : 2 < p) (e : ℕ) : 2 ^ e % p ≠ 0 := by
    intro hd
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h)
      (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hd))
  obtain ⟨x, hxl, hxu, hx⟩ : ∃ x : ℕ, 2 * u.1 < x ∧ x ≤ 2 * u.1 + 2 ∧ m % 5 ≠ 2 ^ x % 5 := by
    let a := 2 * u.1 + 1
    by_cases h : m % 5 = 2 ^ a % 5
    · refine ⟨a + 1, by unfold a; omega, by unfold a; omega, ?_⟩
      have ha := nz (by decide : Nat.Prime 5) (by decide) a
      rw [pow_succ]
      omega
    · exact ⟨a, by unfold a; omega, by unfold a; omega, h⟩
  obtain ⟨y, hyl, hyu, hy⟩ : ∃ y : ℕ, 5 * u.2 < y ∧ y ≤ 5 * u.2 + 2 ∧
      m % 7 ≠ (2 ^ x + 5 * 2 ^ y) % 7 := by
    let a := 5 * u.2 + 1
    by_cases h : m % 7 = (2 ^ x + 5 * 2 ^ a) % 7
    · refine ⟨a + 1, by unfold a; omega, by unfold a; omega, ?_⟩
      have ha := nz (by decide : Nat.Prime 7) (by decide) a
      rw [pow_succ]
      omega
    · exact ⟨a, by unfold a; omega, by unfold a; omega, h⟩
  by_cases h : m % 3 = (2 ^ x + 5 * 2 ^ y) % 3
  · have hy' := nz (by decide : Nat.Prime 3) (by decide) y
    refine ⟨(x, y + 3), hxl, hxu, by dsimp; omega, by dsimp; omega, ?_⟩
    change m % 3 ≠ (2 ^ x + 5 * 2 ^ (y + 3)) % 3 ∧
      m % 5 ≠ (2 ^ x + 5 * 2 ^ (y + 3)) % 5 ∧
      m % 7 ≠ (2 ^ x + 5 * 2 ^ (y + 3)) % 7
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
    omega
  · exact ⟨(x, y), hxl, hxu, hyl, by dsimp; omega, h, by dsimp; omega, hy⟩

/-- A rectangle containing complete cells lies in the permitted region. -/
lemma wheel (m : ℕ) (hm : 100001 < m) :
  let L := Nat.log 2 m
  let s := fun z : ℕ × ℕ => 2 ^ z.1 + 5 * 2 ^ z.2
  let D := (Icc 1 L ×ˢ Icc 1 L).filter fun z => m < 8 * (m - s z)
  let W := D.filter fun z =>
    m % 3 ≠ s z % 3 ∧ m % 5 ≠ s z % 5 ∧ m % 7 ≠ s z % 7
  ((L - 3) / 2) * ((L - 3) / 5) ≤ W.card := by
  intro L s D W
  let J := range ((L - 3) / 2) ×ˢ range ((L - 3) / 5)
  have hL : 16 ≤ L := Nat.le_log_of_pow_le (by decide) (by
    rw [show (2 : ℕ) ^ 16 = 65536 by decide]
    omega)
  have hh : 8 * 2 ^ (L - 3) ≤ m := by
    calc
      _ = 2 ^ (3 + (L - 3)) := by rw [pow_add, show (2 : ℕ) ^ 3 = 8 by decide]
      _ = 2 ^ L := by rw [show 3 + (L - 3) = L by omega]
      _ ≤ m := Nat.pow_log_le_self 2 (by omega)
  choose f hf using cell m
  have hmap : Set.MapsTo f (↑J : Set (ℕ × ℕ)) (↑W : Set (ℕ × ℕ)) := by
    intro u hu
    obtain ⟨ha, hb⟩ := mem_product.mp (show u ∈ J from hu)
    have h₁ := mem_range.mp ha
    have h₂ := mem_range.mp hb
    obtain ⟨hx, hx', hy, hy', h₃, h₅, h₇⟩ := hf u
    have px := Nat.pow_le_pow_right (by decide : 0 < 2) (show (f u).1 ≤ L - 3 by omega)
    have py := Nat.pow_le_pow_right (by decide : 0 < 2) (show (f u).2 ≤ L - 3 by omega)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩, h₃, h₅, h₇⟩
    unfold s
    omega
  have hinj : Set.InjOn f (↑J : Set (ℕ × ℕ)) := by
    intro u _ v _ h
    have hu := hf u
    have hv := hf v
    rw [h] at hu
    apply Prod.ext <;> omega
  simpa only [J, card_product, card_range] using card_le_card_of_injOn f hmap hinj

/-- The quotient by the least prime factor cannot still be composite. -/
lemma two_factors {n m : ℕ} (hn : 1 < n) (hnm : n ≤ m)
    (hrough : m < n.minFac ^ 3) (hcomp : ¬ n.Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q ^ 3 ∧ n = q * r := by
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨r, hr⟩ := Nat.minFac_dvd n
  have hr₂ : 2 ≤ r := by
    by_contra h
    have : r = 0 ∨ r = 1 := by omega
    rcases this with h | h
    · rw [h, mul_zero] at hr
      omega
    · rw [h, mul_one] at hr
      exact hcomp ((congrArg Nat.Prime hr).mpr hq)
  have hqr : n.minFac ≤ r := Nat.minFac_le_of_dvd hr₂ (by rw [hr]; exact dvd_mul_left _ _)
  refine ⟨n.minFac, r, hq, ?_, hqr, hrough, hr⟩
  by_contra h
  have hmin : n.minFac ≤ r.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show r ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd r).trans (show r ∣ n by rw [hr]; exact dvd_mul_left _ _))
  refine (not_lt_of_ge (show n.minFac ^ 3 ≤ m from ?_)) hrough
  calc
    _ = n.minFac * n.minFac ^ 2 := pow_succ' _ 2
    _ ≤ n.minFac * r.minFac ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmin 2)
    _ ≤ n.minFac * r := Nat.mul_le_mul_left _ (Nat.minFac_sq_le_self (by omega) h)
    _ = n := hr.symm
    _ ≤ m := hnm

/-- The two semiprime estimates leave a quantitative lower bound on
the number of prime residuals, counting exponent pairs. -/
lemma lower (h₁ : H1) (h₂ : H2) (h₃ : H3) (m : ℕ) (hm : 100001 < m) (ho : Odd m) :
  let L := Nat.log 2 m
  let s := fun z : ℕ × ℕ => 2 ^ z.1 + 5 * 2 ^ z.2
  let D := (Icc 1 L ×ˢ Icc 1 L).filter fun z => m < 8 * (m - s z)
  ((L - 3) / 2) * ((L - 3) / 5) ≤
    L * (20 * (D.filter fun z => (m - s z).Prime).card) := by
  intro L s D
  let W := D.filter fun z =>
    m % 3 ≠ s z % 3 ∧ m % 5 ≠ s z % 5 ∧ m % 7 ≠ s z % 7
  let R := D.filter fun z => m < (m - s z).minFac ^ 3
  let B := fun P : ℕ → ℕ → Prop =>
    (D.filter fun z => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q ^ 3 ∧
      m - s z = q * r ∧ P q r).card
  let C := R.filter fun z => ¬ (m - s z).Prime
  have split (P Q : ℕ → ℕ → Prop) (h : ∀ q r, P q r ∨ Q q r) :
      C.card ≤ B P + B Q := by
    let A := fun T : ℕ → ℕ → Prop =>
      D.filter fun z => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ m < q ^ 3 ∧
        m - s z = q * r ∧ T q r
    have sub : C ⊆ A P ∪ A Q := by
      intro z hz
      obtain ⟨hzR, hc⟩ := mem_filter.mp hz
      obtain ⟨hzD, ht⟩ := mem_filter.mp hzR
      have hsize : m < 8 * (m - s z) := (mem_filter.mp hzD).2
      obtain ⟨q, r, hq, hr, hqr, hu, he⟩ :=
        two_factors (show 1 < m - s z by omega) (Nat.sub_le _ _) ht hc
      rcases h q r with hp | hp
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hzD, q, r, hq, hr, hqr, hu, he, hp⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hzD, q, r, hq, hr, hqr, hu, he, hp⟩))
    exact (card_le_card sub).trans (card_union_le _ _)
  have cut₁ := split (fun q r => q ^ 5 ≤ r ^ 3) (fun q r => r ^ 3 < q ^ 5)
    (fun _ _ => le_or_gt _ _)
  have cut₂ := split (fun q r => q ^ 6 ≤ r ^ 5) (fun q r => r ^ 5 < q ^ 6)
    (fun _ _ => le_or_gt _ _)
  have small : 20 * (B (fun q r => q ^ 5 ≤ r ^ 3) + B (fun q r => q ^ 6 ≤ r ^ 5)) ≤
      19 * R.card := h₂ m hm ho
  have large : 20 * (B (fun q r => r ^ 3 < q ^ 5) + B (fun q r => r ^ 5 < q ^ 6)) ≤
      19 * R.card := h₃ m hm ho
  have hcount : 20 * C.card ≤ 19 * R.card := by omega
  have hparts : (R.filter fun z => (m - s z).Prime).card + C.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun z => (m - s z).Prime)
  have hsub : (R.filter fun z => (m - s z).Prime) ⊆ (D.filter fun z => (m - s z).Prime) := by
    intro z hz
    obtain ⟨hzR, hp⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hzR).1, hp⟩
  have hcard := card_le_card hsub
  calc
    _ ≤ W.card := wheel m hm
    _ ≤ L * R.card := h₁ m hm ho
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a155904_R2.H2 := by
  intro h₁ h₂ h₃ m _ ho hm
  let L := Nat.log 2 m
  have hL : 16 ≤ L := Nat.le_log_of_pow_le (by decide) (by
    rw [show (2 : ℕ) ^ 16 = 65536 by decide]
    omega)
  have hpos : 0 < (L - 3) / 2 * ((L - 3) / 5) := Nat.mul_pos (by omega) (by omega)
  have hp := lt_of_lt_of_le hpos (lower h₁ h₂ h₃ m hm ho)
  obtain ⟨z, hz⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hp))
  obtain ⟨hzD, hprime⟩ := mem_filter.mp hz
  obtain ⟨hzL, hsize⟩ := mem_filter.mp hzD
  change m < 8 * (m - (2 ^ z.1 + 5 * 2 ^ z.2)) at hsize
  obtain ⟨hx, hy⟩ := mem_product.mp hzL
  refine ⟨m - (2 ^ z.1 + 5 * 2 ^ z.2), z.1, z.2, hprime, ?_,
    (mem_Icc.mp hx).1, (mem_Icc.mp hy).1, ?_⟩ <;> omega

end OMA.R_oeis_a155904_R2_H2_R1
