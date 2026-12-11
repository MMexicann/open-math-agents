import OMAReductions.R_Erdos52_erdos_52_R1

-- Credit: @MMexicann

open Finset
open scoped Pointwise

namespace OMA.R_Erdos52_erdos_52_R1_H2_R2

-- A divisor estimate uniform up to the square of a growing height bound.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ n k : ℕ, 1 ≤ n → k ≠ 0 →
    k ≤ (n ^ Nat.sqrt (Nat.log 2 (Nat.log 2 n))) ^ 2 →
    (k.divisors.card : ℝ) ≤ A * (n : ℝ)^δ

-- Extract a large set of rational multiples of one scale. There is no common
-- denominator assumption and the numerators and denominators need not be coprime.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset ℤ) (M : ℕ),
    (S+S).card ≤ M → (S*S).card ≤ M →
    (S.card : ℝ)^(2+ε) < (min (addEnergy S S) (mulEnergy S S) : ℝ) →
    (∀ x ∈ S, S.card ≤ 8 * (S.filter (fun y =>
      S.card^2 ≤ 8*M*((S ×ˢ S).filter (fun p => p.1+p.2 = x+y)).card ∧
      S.card^2 ≤ 8*M*((S ×ˢ S).filter (fun p => p.1*p.2 = x*y)).card)).card) →
    (M : ℝ) < c * (S.card : ℝ)^(2-ε) →
    ∃ (B : Finset ℤ) (a : ℤ) (p q : ℤ → ℕ), B ⊆ S ∧ a ≠ 0 ∧
      (S.card : ℝ)^(2-ε/2) ≤ (B.card : ℝ)^2 ∧
      ∀ x ∈ B, p x ≠ 0 ∧ q x ≠ 0 ∧
        p x ≤ S.card ^ Nat.sqrt (Nat.log 2 (Nat.log 2 S.card)) ∧
        q x ≤ S.card ^ Nat.sqrt (Nat.log 2 (Nat.log 2 S.card)) ∧
        x * (q x : ℤ) = a * (p x : ℤ)

-- If p is small, dividing the exponent e into groups of b costs a factor
-- b^b. Large primes absorb the entire divisor contribution at no cost.
lemma hd_local {b p : ℕ} (hb : 0 < b) (hp : 2 ≤ p) (e : ℕ) :
    (e+1)^b ≤ (if p < 2^b then b^b else 1) * p^e := by
  by_cases h : p < 2^b
  · rw [ite_eq_left h]
    calc
      _ ≤ (b * (e / b + 1)) ^ b := Nat.pow_le_pow_left (Nat.lt_mul_div_succ e hb) b
      _ ≤ (b * 2 ^ (e / b)) ^ b := Nat.pow_le_pow_left
        (Nat.mul_le_mul_left b Nat.lt_two_pow_self) b
      _ = b ^ b * 2 ^ (e / b * b) := by rw [mul_pow, pow_mul]
      _ ≤ b ^ b * 2 ^ e := Nat.mul_le_mul_left _ <|
        Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e b)
      _ ≤ b ^ b * p ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp e)
  · rw [ite_eq_right h, one_mul]
    calc
      _ ≤ (2 ^ e)^b := Nat.pow_le_pow_left Nat.lt_two_pow_self b
      _ = (2 ^ b)^e := by rw [← pow_mul, Nat.mul_comm e b, pow_mul]
      _ ≤ p^e := Nat.pow_le_pow_left (le_of_not_gt h) e

lemma hd_cost (b : ℕ) : (b^b)^(2^b) ≤ 2^(2^(3*b)) := by
  have hb : b ≤ 2^b := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ ((2^b)^b)^(2^b) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hb b) _
    _ = 2^(b*b*2^b) := by rw [pow_mul 2 (b*b), pow_mul 2 b]
    _ ≤ 2^((2^b)*(2^b)*2^b) := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hb hb))
    _ = 2^(2^(3*b)) := by rw [← pow_add, ← pow_add, show b+b+b = 3*b by omega]

-- This bound applies to every positive k and every positive integral b.
lemma divisor_power_bound {k b : ℕ} (hk : k ≠ 0) (hb : 0 < b) :
    k.divisors.card ^ b ≤ 2^(2^(3*b)) * k := by
  have hc : (k.primeFactors.filter (fun p => p < 2^b)).card ≤ 2^b := by
    refine le_trans (card_le_card (t := range (2^b)) ?_) (card_range _).le
    exact fun p hp => mem_range.mpr (mem_filter.mp hp).2
  rw [Nat.card_divisors hk, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ k.primeFactors,
        (if p < 2^b then b^b else 1) * p^(k.factorization p) := by
      refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      exact fun p hp => hd_local hb (Nat.prime_of_mem_primeFactors hp).two_le _
    _ = (b^b)^((k.primeFactors.filter (fun p => p < 2^b)).card) * k := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hk,
        ← prod_filter (fun p => p < 2^b) (fun _ => b^b), prod_const]
    _ ≤ (b^b)^(2^b) * k := Nat.mul_le_mul_right _ <|
      Nat.pow_le_pow_right (by positivity) hc
    _ ≤ 2^(2^(3*b)) * k := Nat.mul_le_mul_right _ (hd_cost b)

-- Explicit crossover with unit constant. Write h = sqrt(log2(log2 n)).
-- At b = 4*d*h the cost is at most n once h ≥ 12*d.
lemma height_divisors_eventual {n k d : ℕ} (hn : 1 ≤ n) (hk : k ≠ 0) (hd : 0 < d)
    (hlarge : 12*d ≤ Nat.sqrt (Nat.log 2 (Nat.log 2 n)))
    (hsize : k ≤ (n ^ Nat.sqrt (Nat.log 2 (Nat.log 2 n))) ^ 2) :
    k.divisors.card ^ d ≤ n := by
  let h := Nat.sqrt (Nat.log 2 (Nat.log 2 n))
  change 12*d ≤ h at hlarge
  change k ≤ (n^h)^2 at hsize
  have hh : 0 < h := by omega
  have hb : 0 < d*(4*h) := by positivity
  have hlog : 3*(d*(4*h)) ≤ Nat.log 2 (Nat.log 2 n) := by
    calc
      _ = (12*d)*h := by ring
      _ ≤ h*h := Nat.mul_le_mul_right _ hlarge
      _ ≤ _ := Nat.sqrt_le _
  have hnlog : Nat.log 2 n ≠ 0 := by
    intro hz
    rw [hz, Nat.log_zero_right] at hlog
    omega
  have hcost : 2^(2^(3*(d*(4*h)))) ≤ n :=
    Nat.pow_le_of_le_log (by omega) (Nat.pow_le_of_le_log hnlog hlog)
  apply (Nat.pow_le_pow_iff_left (by positivity : 4*h ≠ 0)).mp
  calc
    _ = k.divisors.card ^ (d*(4*h)) := by rw [← pow_mul]
    _ ≤ 2^(2^(3*(d*(4*h)))) * k := divisor_power_bound hk hb
    _ ≤ n * (n^h)^2 := Nat.mul_le_mul hcost hsize
    _ = n^(1+h*2) := by rw [pow_add, pow_one, pow_mul]
    _ ≤ n^(4*h) := Nat.pow_le_pow_right hn (by omega)

lemma height_divisors : H1 := by
  intro δ hδ
  obtain ⟨d, hd⟩ := exists_nat_gt δ⁻¹
  have hd' : 0 < (d : ℝ) := lt_trans (inv_pos.mpr hδ) hd
  have hd0 : 0 < d := by exact_mod_cast hd'
  have hexp : (d : ℝ)⁻¹ ≤ δ := (inv_le_comm₀ hδ hd').mp hd.le
  let N : ℕ := 2 ^ (2 ^ ((12*d)^2))
  let A : ℕ := (N ^ (12*d))^2
  have hN : 0 < N := by dsimp [N]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, by exact_mod_cast hA, ?_⟩
  intro n k hn hk hsize
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA' : 1 ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A from hA)
  have hpow : 1 ≤ (n : ℝ)^δ := Real.one_le_rpow hn' hδ.le
  by_cases hlarge : 12*d ≤ Nat.sqrt (Nat.log 2 (Nat.log 2 n))
  · have hbound := height_divisors_eventual hn hk hd0 hlarge hsize
    have hc : (k.divisors.card : ℝ)^d ≤ (n : ℝ) := by exact_mod_cast hbound
    calc
      _ = ((k.divisors.card : ℝ)^d)^((d : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hd0.ne').symm
      _ ≤ (n : ℝ)^((d : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hc (by positivity)
      _ ≤ (n : ℝ)^δ := Real.rpow_le_rpow_of_exponent_le hn' hexp
      _ ≤ (A : ℝ) * (n : ℝ)^δ := le_mul_of_one_le_left (by positivity) hA'
  · have hs := lt_of_not_ge hlarge
    have hnN : n < N := Nat.lt_pow_of_log_lt (by decide)
      (Nat.lt_pow_of_log_lt (by decide) (Nat.sqrt_lt'.mp hs))
    have hsmall : k.divisors.card ≤ A := by
      refine (Nat.card_divisors_le_self k).trans (hsize.trans ?_)
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hnN.le _).trans
        (Nat.pow_le_pow_right hN hs.le)) _
    exact (show (k.divisors.card : ℝ) ≤ (A : ℝ) by exact_mod_cast hsmall).trans
      (le_mul_of_one_le_right (by positivity) hpow)


-- If each endpoint has at most D possible labels and a label pair determines
-- the edge product, Cauchy costs D². In particular we need no individual
-- bound on the number of representations of a single rational product.
lemma label_bound {L : Type*} [DecidableEq L] (B : Finset ℤ)
    (U : ℤ → Finset L) (F : ℤ × ℤ → L × L) (D : ℕ)
    (hn : ∀ x ∈ B, x ≠ 0) (hd : ∀ x ∈ B, (U x).card ≤ D)
    (hu : ∀ e ∈ B ×ˢ B, (F e).1 ∈ U e.1 ∧ (F e).2 ∈ U e.2)
    (hf : ∀ e ∈ B ×ˢ B, ∀ e' ∈ B ×ˢ B, F e = F e' → e.1 * e.2 = e'.1 * e'.2) :
    B.card ^ 2 ≤ ((B ×ˢ B).image F).card * D^2 := by
  by_cases hb : B.card = 0
  · simp [hb]
  let E := B ×ˢ B
  let V := B.biUnion U
  let d := fun l => (B.filter (fun x => l ∈ U x)).card
  let r := fun l => (E.filter (fun e => F e = l)).card
  have hsum : ∑ l ∈ V, d l ≤ B.card * D := by
    calc
      _ = ∑ x ∈ B, (V.filter (fun l => l ∈ U x)).card := by
        simp only [d, card_eq_sum_ones, sum_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ B, D := by
        refine sum_le_sum fun x hx => le_trans (card_le_card ?_) (hd x hx)
        exact fun _ hl => (mem_filter.mp hl).2
      _ = _ := by simp
  have hsq (l : L × L) : r l ^ 2 ≤ d l.1 * d l.2 := by
    have h₁ : r l ≤ d l.1 := by
      apply card_le_card_of_injOn Prod.fst
      · intro e he
        obtain ⟨he,h⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_product.mp he).1, h ▸ (hu e he).1⟩
      · intro e he e' he' h
        obtain ⟨he,h₁⟩ := mem_filter.mp he
        obtain ⟨he',h₂⟩ := mem_filter.mp he'
        have hh := hf e he e' he' (h₁.trans h₂.symm)
        rw [h] at hh
        exact Prod.ext h (mul_left_cancel₀ (hn _ (mem_product.mp he').1) hh)
    have h₂ : r l ≤ d l.2 := by
      apply card_le_card_of_injOn Prod.snd
      · intro e he
        obtain ⟨he,h⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨(mem_product.mp he).2, h ▸ (hu e he).2⟩
      · intro e he e' he' h
        obtain ⟨he,h₁⟩ := mem_filter.mp he
        obtain ⟨he',h₂⟩ := mem_filter.mp he'
        have hh := hf e he e' he' (h₁.trans h₂.symm)
        rw [h] at hh
        exact Prod.ext (mul_right_cancel₀ (hn _ (mem_product.mp he').2) hh) h
    exact (sq _).le.trans (Nat.mul_le_mul h₁ h₂)
  have hsub : E.image F ⊆ V ×ˢ V := by
    intro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨e.1,(mem_product.mp he).1,(hu e he).1⟩,
      mem_biUnion.mpr ⟨e.2,(mem_product.mp he).2,(hu e he).2⟩⟩
  have hcs : (∑ l ∈ E.image F, r l)^2 ≤ (E.image F).card * ∑ l ∈ E.image F, r l ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) (E.image F) 1 r
  have hmass : ∑ l ∈ E.image F, r l ^ 2 ≤ (B.card * D)^2 := by
    calc
      _ ≤ ∑ l ∈ E.image F, d l.1 * d l.2 := sum_le_sum fun l _ => hsq l
      _ ≤ ∑ l ∈ V ×ˢ V, d l.1 * d l.2 := sum_le_sum_of_subset hsub
      _ = (∑ l ∈ V, d l)^2 := by rw [sum_product, sq, sum_mul_sum]
      _ ≤ _ := Nat.pow_le_pow_left hsum _
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (Nat.pos_of_ne_zero hb) 2)
  calc
    _ = E.card ^ 2 := by simp only [E, card_product]; ring
    _ = (∑ l ∈ E.image F, r l)^2 := congrArg (· ^ 2) (card_eq_sum_card_image F E)
    _ ≤ _ := hcs
    _ ≤ (E.image F).card * (B.card * D)^2 := Nat.mul_le_mul_left _ hmass
    _ = _ := by unfold E; ring

-- Reduce the rational product before assigning the two labels. This step
-- permits arbitrarily large common factors between opposite endpoints.
lemma split_labels (B : Finset ℤ) (a : ℤ) (p q : ℤ → ℕ) (H : ℕ) (ha : a ≠ 0)
    (h : ∀ x ∈ B, p x ≠ 0 ∧ q x ≠ 0 ∧ p x ≤ H ∧ q x ≤ H ∧
      x * (q x : ℤ) = a * (p x : ℤ)) :
    ∃ (N D : ℤ → ℕ) (F : ℤ × ℤ → (ℕ × ℕ) × (ℕ × ℕ)),
      (∀ w ∈ B*B, N w ≠ 0 ∧ D w ≠ 0 ∧ N w ≤ H^2 ∧ D w ≤ H^2 ∧
        w * (D w : ℤ) = a^2 * (N w : ℤ)) ∧
      ∀ e ∈ B ×ˢ B,
        (F e).1 ∈ (p e.1).divisors ×ˢ (q e.1).divisors ∧
        (F e).2 ∈ (p e.2).divisors ×ˢ (q e.2).divisors ∧
        N (e.1 * e.2) = (F e).1.1 * (F e).2.1 ∧
        D (e.1 * e.2) = (F e).1.2 * (F e).2.2 := by
  classical
  have he (x : ℤ) (hx : x ∈ B) (y : ℤ) (hy : y ∈ B) :
      x*y * ((q x * q y : ℕ) : ℤ) = a^2 * ((p x * p y : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm,
      (h x hx).2.2.2.2, (h y hy).2.2.2.2]
    ring
  have hred (w : ℤ) (hw : w ∈ B*B) :
      ∃ (N D : ℕ), N ≠ 0 ∧ D ≠ 0 ∧ N ≤ H^2 ∧ D ≤ H^2 ∧
        w * (D : ℤ) = a^2 * (N : ℤ) ∧ N.Coprime D := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hw
    have hu := mul_ne_zero (h x hx).1 (h y hy).1
    have hv := mul_ne_zero (h x hx).2.1 (h y hy).2.1
    obtain ⟨g,N,D,hg,hc,hn,hd⟩ := Nat.exists_coprime'
      (Nat.gcd_pos_of_pos_left (q x * q y) (Nat.pos_of_ne_zero hu))
    refine ⟨N,D,?_,?_,?_,?_,?_,hc⟩
    · exact left_ne_zero_of_mul (hn ▸ hu : N * g ≠ 0)
    · exact left_ne_zero_of_mul (hd ▸ hv : D * g ≠ 0)
    · rw [sq]
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) ⟨g,hn⟩).trans
        (Nat.mul_le_mul (h x hx).2.2.1 (h y hy).2.2.1)
    · rw [sq]
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) ⟨g,hd⟩).trans
        (Nat.mul_le_mul (h x hx).2.2.2.1 (h y hy).2.2.2.1)
    · have hxy := he x hx y hy
      rw [hd, hn, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc] at hxy
      exact mul_right_cancel₀ (show (g : ℤ) ≠ 0 by positivity) hxy
  choose! N D hr using hred
  have hf (e : ℤ × ℤ) (he' : e ∈ B ×ˢ B) :
      ∃ f : (ℕ × ℕ) × (ℕ × ℕ),
        f.1 ∈ (p e.1).divisors ×ˢ (q e.1).divisors ∧
        f.2 ∈ (p e.2).divisors ×ˢ (q e.2).divisors ∧
        N (e.1 * e.2) = f.1.1 * f.2.1 ∧ D (e.1 * e.2) = f.1.2 * f.2.2 := by
    rcases e with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := mem_product.mp he'
    obtain ⟨_,_,_,_,hwd,hcop⟩ := hr _ (mul_mem_mul hx hy)
    have hcross : N (x*y) * (q x * q y) = D (x*y) * (p x * p y) := by
      have hh : ((N (x*y) : ℤ) * ((q x * q y : ℕ) : ℤ)) =
          ((D (x*y) : ℤ) * ((p x * p y : ℕ) : ℤ)) := by
        apply mul_left_cancel₀ (pow_ne_zero 2 ha)
        rw [← mul_assoc, ← hwd, mul_assoc, mul_comm (D (x*y) : ℤ),
          ← mul_assoc, he x hx y hy]
        ring
      exact_mod_cast hh
    have hp : N (x*y) ∣ p x * p y :=
      hcop.dvd_mul_left.mp (hcross ▸ dvd_mul_right (N (x*y)) (q x * q y))
    have hq : D (x*y) ∣ q x * q y :=
      hcop.symm.dvd_mul_left.mp (hcross.symm ▸ dvd_mul_right (D (x*y)) (p x * p y))
    obtain ⟨u,v,hu,hv,hn⟩ := exists_dvd_and_dvd_of_dvd_mul hp
    obtain ⟨r,s,hr',hs,hd⟩ := exists_dvd_and_dvd_of_dvd_mul hq
    exact ⟨((u,r),(v,s)),
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,(h x hx).1⟩,
        Nat.mem_divisors.mpr ⟨hr',(h x hx).2.1⟩⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hv,(h y hy).1⟩,
        Nat.mem_divisors.mpr ⟨hs,(h y hy).2.1⟩⟩, hn, hd⟩
  choose! F hF using hf
  refine ⟨N,D,F,?_,hF⟩
  intro w hw
  obtain ⟨hu,hv,hn,hd,he',_⟩ := hr _ hw
  exact ⟨hu,hv,hn,hd,he'⟩

-- The exponent six consists of two divisor choices at a product and two
-- at each of its endpoints. This applies to every finite rational cluster.
lemma cluster_bound (B : Finset ℤ) (a : ℤ) (p q : ℤ → ℕ) (H d : ℕ) (ha : a ≠ 0)
    (h : ∀ x ∈ B, p x ≠ 0 ∧ q x ≠ 0 ∧ p x ≤ H ∧ q x ≤ H ∧
      x * (q x : ℤ) = a * (p x : ℤ))
    (ht : ∀ k : ℕ, k ≠ 0 → k ≤ H^2 → k.divisors.card ≤ d) :
    B.card ^ 2 ≤ (B*B).card * d^6 := by
  obtain ⟨N,D,F,hw,hf⟩ := split_labels B a p q H ha h
  let U := fun x => (p x).divisors ×ˢ (q x).divisors
  have hn : ∀ x ∈ B, x ≠ 0 := by
    intro x hx h0
    have hh := (h x hx).2.2.2.2
    apply mul_ne_zero ha (show (p x : ℤ) ≠ 0 by exact_mod_cast (h x hx).1)
    rw [← hh, h0, zero_mul]
  have hd : ∀ x ∈ B, (U x).card ≤ d^2 := by
    intro x hx
    obtain ⟨hp,hq,hp',hq',_⟩ := h x hx
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) H
    unfold U
    rw [card_product, sq]
    exact Nat.mul_le_mul (ht _ hp (hp'.trans hh)) (ht _ hq (hq'.trans hh))
  have hu : ∀ e ∈ B ×ˢ B, (F e).1 ∈ U e.1 ∧ (F e).2 ∈ U e.2 :=
    fun e he => ⟨(hf e he).1, (hf e he).2.1⟩
  have heq : ∀ e ∈ B ×ˢ B, ∀ e' ∈ B ×ˢ B, F e = F e' → e.1 * e.2 = e'.1 * e'.2 := by
    intro e he e' he' heq
    have h₁ := hw _ (mul_mem_mul (mem_product.mp he).1 (mem_product.mp he).2)
    have h₂ := hw _ (mul_mem_mul (mem_product.mp he').1 (mem_product.mp he').2)
    have hN := (hf _ he).2.2.1.trans
      ((congrArg (fun f : (ℕ × ℕ) × (ℕ × ℕ) => f.1.1 * f.2.1) heq).trans
        (hf _ he').2.2.1.symm)
    have hD := (hf _ he).2.2.2.trans
      ((congrArg (fun f : (ℕ × ℕ) × (ℕ × ℕ) => f.1.2 * f.2.2) heq).trans
        (hf _ he').2.2.2.symm)
    have hh := h₁.2.2.2.2
    rw [hD, hN, ← h₂.2.2.2.2] at hh
    exact mul_right_cancel₀ (by exact_mod_cast h₂.2.1) hh
  let L := ((B ×ˢ B).image F)
  let G := fun w => L.filter (fun f => N w = f.1.1 * f.2.1 ∧ D w = f.1.2 * f.2.2)
  have hg (w : ℤ) (hwb : w ∈ B * B) : (G w).card ≤ d^2 := by
    obtain ⟨hn',hd',hnl,hdl,_⟩ := hw _ hwb
    have hle : (G w).card ≤ ((N w).divisors ×ˢ (D w).divisors).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro f hff
        obtain ⟨_,hN,hD⟩ := mem_filter.mp hff
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_,hN⟩,hn'⟩,
          Nat.mem_divisors.mpr ⟨⟨_,hD⟩,hd'⟩⟩
      · intro f hf₁ g hg₁ hfg
        obtain ⟨_,hN,hD⟩ := mem_filter.mp hf₁
        obtain ⟨_,hN',hD'⟩ := mem_filter.mp hg₁
        have hnz := left_ne_zero_of_mul (hN' ▸ hn' : g.1.1 * g.2.1 ≠ 0)
        have hdz := left_ne_zero_of_mul (hD' ▸ hd' : g.1.2 * g.2.2 ≠ 0)
        rw [hfg] at hN hD
        exact Prod.ext hfg (Prod.ext (mul_left_cancel₀ hnz (hN.symm.trans hN'))
          (mul_left_cancel₀ hdz (hD.symm.trans hD')))
    rw [card_product] at hle
    rw [sq]
    exact hle.trans (Nat.mul_le_mul (ht _ hn' hnl) (ht _ hd' hdl))
  have hL : L.card ≤ (B*B).card * d^2 := by
    calc
      _ ≤ ((B*B).biUnion G).card := by
        apply card_le_card
        intro f hff
        obtain ⟨e,he,rfl⟩ := mem_image.mp hff
        exact mem_biUnion.mpr ⟨e.1 * e.2,
          mul_mem_mul (mem_product.mp he).1 (mem_product.mp he).2,
          mem_filter.mpr ⟨mem_image_of_mem F he, (hf _ he).2.2⟩⟩
      _ ≤ ∑ w ∈ B*B, (G w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ B*B, d^2 := sum_le_sum hg
      _ = _ := by simp
  calc
    _ ≤ L.card * (d^2)^2 := label_bound B U F _ hn hd hu heq
    _ ≤ ((B*B).card * d^2) * (d^2)^2 := Nat.mul_le_mul_right _ hL
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R1.H2 := by
  intro h₁ h₂ ε hε he
  obtain ⟨A,hA,hτ⟩ := h₁ (ε/12) (by positivity)
  obtain ⟨c,hc,hc'⟩ := h₂ ε hε he
  refine ⟨min c (A^6)⁻¹, by positivity, ?_⟩
  intro S M hs hp hen hpop
  by_contra! h
  have hn : 1 ≤ S.card := by
    by_contra! hn
    rw [show S.card = 0 by omega, Nat.cast_zero, Real.zero_rpow (by linarith : 2-ε ≠ 0),
      mul_zero] at h
    exact (Nat.cast_nonneg M).not_gt h
  have hn' : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card from hn)
  have hm := h.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hm' : (M : ℝ)*A^6 < (S.card : ℝ)^(2-ε) := by
    have hh := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    rw [inv_mul_eq_div] at hh
    exact (lt_div_iff₀ (by positivity : 0 < A^6)).mp hh
  obtain ⟨B,a,p,q,hB,ha,hsize,hb⟩ := hc' S M hs hp hen hpop hm
  let d := ⌊A * (S.card : ℝ)^(ε/12)⌋₊
  have hcb := cluster_bound B a p q _ d ha hb
    (fun k hk hle => Nat.le_floor (hτ _ k hn hk hle))
  have hp' : (B*B).card ≤ M := (card_le_card (mul_subset_mul hB hB)).trans hp
  have hcb' : (B.card : ℝ)^2 ≤ M * (d : ℝ)^6 := by
    exact_mod_cast hcb.trans (Nat.mul_le_mul_right _ hp')
  have hd : (d : ℝ) ≤ A * (S.card : ℝ)^(ε/12) := Nat.floor_le (by positivity)
  apply (lt_irrefl ((S.card : ℝ)^(2-ε/2)))
  calc
    _ ≤ (M : ℝ) * (d : ℝ)^6 := hsize.trans hcb'
    _ ≤ M * (A * (S.card : ℝ)^(ε/12))^6 := by gcongr
    _ = ((M : ℝ) * A^6) * (S.card : ℝ)^(ε/2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn'.le, ← mul_assoc]
      rw [show ε/12 * ((6 : ℕ) : ℝ) = ε/2 by norm_num; ring]
    _ < (S.card : ℝ)^(2-ε) * (S.card : ℝ)^(ε/2) :=
      mul_lt_mul_of_pos_right hm' (by positivity)
    _ = (S.card : ℝ)^(2-ε/2) := by rw [← Real.rpow_add hn']; congr 1; ring

end OMA.R_Erdos52_erdos_52_R1_H2_R2
