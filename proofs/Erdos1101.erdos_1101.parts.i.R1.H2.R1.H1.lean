import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Credit: @MMexicann

open Filter Finset

-- Multiplying by the new modulus preserves avoidance of the earlier ones.
private lemma sieve_multiple_count (u : ℕ → ℕ) (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) (r K : ℕ) :
    ((Icc 1 K).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).card =
    (((Icc 1 (u r * K)).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).filter
      fun j => u r ∣ j).card := by
  have hr : 0 < u r := Nat.zero_lt_of_lt (hu r)
  refine card_bij (fun j _ => u r * j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hb, ha⟩ := mem_filter.mp hj
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hr hpos, Nat.mul_le_mul_left _ hle⟩, ?_⟩, dvd_mul_right _ _⟩
    intro i hi hd
    exact ha i hi ((hc i r (ne_of_lt (mem_range.mp hi))).dvd_mul_left.mp hd)
  · intro a _ b _ he
    exact Nat.eq_of_mul_eq_mul_left hr he
  · intro j hj
    obtain ⟨hb, q, rfl⟩ := mem_filter.mp hj
    obtain ⟨hb', ha⟩ := mem_filter.mp hb
    obtain ⟨hpos, hle⟩ := mem_Icc.mp hb'
    refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, Nat.le_of_mul_le_mul_left hle hr⟩, ?_⟩, rfl⟩
    · by_contra! h
      rw [show q = 0 by omega, mul_zero] at hpos
      omega
    · intro i hi hd
      exact ha i hi (dvd_mul_of_dvd_right hd _)

-- Exact survivor count on a whole number of periods, including composite moduli.
private lemma sieve_period_count (u : ℕ → ℕ) (hu : ∀ i, 1 < u i)
    (hc : ∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) (r L : ℕ)
    (hL : (∏ i ∈ range r, u i) ∣ L) :
    (((Icc 1 L).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).card : ℝ) =
      (L : ℝ) * ∏ i ∈ range r, (1 - 1 / (u i : ℝ)) := by
  induction r generalizing L with
  | zero => simp [Nat.card_Icc]
  | succ r ih =>
    rw [prod_range_succ] at hL
    obtain ⟨q, hq⟩ := hL
    let K := (∏ i ∈ range r, u i) * q
    have hLK : L = u r * K := by dsimp [K]; rw [hq]; ring
    have hK : (∏ i ∈ range r, u i) ∣ K := dvd_mul_right _ _
    have hp : (∏ i ∈ range r, u i) ∣ L := by
      rw [hLK]
      exact dvd_mul_of_dvd_right hK _
    let S := (Icc 1 L).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j
    have hnew : S.filter (fun j => ¬ u r ∣ j) =
        (fun t : ℕ => (Icc 1 L).filter (fun j => ∀ i ∈ range t, ¬ u i ∣ j)) (r+1) := by
      ext j
      simp only [S, mem_filter, range_add_one, forall_mem_insert]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
    have hold : (S.filter fun j => u r ∣ j).card =
        ((Icc 1 K).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).card := by
      dsimp [S]
      rw [hLK]
      exact (sieve_multiple_count u hu hc r K).symm
    have hsplit := card_filter_add_card_filter_not (s := S) (fun j => u r ∣ j)
    rw [hold, hnew] at hsplit
    have hs := congrArg (fun x : ℕ => (x : ℝ)) hsplit
    dsimp [S] at hs
    rw [Nat.cast_add, ih K hK, ih L hp] at hs
    have hur : (u r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt (hu r)))
    have hdiv : (L : ℝ) * (1 / (u r : ℝ)) = K := by
      rw [hLK, Nat.cast_mul, mul_comm (u r : ℝ), mul_assoc, mul_div_cancel₀ _ hur, mul_one]
    rw [prod_range_succ]
    linear_combination hs + (∏ i ∈ range r, (1 - 1 / (u i : ℝ))) * hdiv

-- Round the target length up to the next full period.
theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1.H1 := by
  intro u hu hc _hs hρ δ hδ
  let ρ := ∏' i : ℕ, (1 - 1 / (u i : ℝ))
  let a := (1 + δ/2) * ρ⁻¹
  have hρ' : 0 < ρ := hρ
  have ha : 0 < a := mul_pos (by linarith) (inv_pos.mpr hρ')
  have hlim : a * ρ < 1 + δ := by
    dsimp [a]
    rw [mul_assoc, inv_mul_cancel₀ hρ'.ne', mul_one]
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a * (∏ i ∈ range r, (1 - 1 / (u i : ℝ))) < 1 + δ := by
    by_cases hm : Multipliable (fun i : ℕ => (1 - 1 / (u i : ℝ)))
    · exact ((hm.tendsto_prod_tprod_nat.const_mul a).eventually (gt_mem_nhds hlim)).exists
    · have h1 : ρ = 1 := tprod_eq_one_of_not_multipliable hm
      rw [h1] at hlim
      exact ⟨0, by simpa only [range_zero, prod_empty] using hlim⟩
  let P := ∏ i ∈ range r, u i
  let d := ∏ i ∈ range r, (1 - 1 / (u i : ℝ))
  have hP : (0 : ℝ) < P := by
    exact_mod_cast (prod_pos (s := range r) (f := u) fun i _ => Nat.zero_lt_of_lt (hu i))
  have hd : 0 ≤ d := by
    refine prod_nonneg fun i _ => sub_nonneg.mpr ?_
    exact div_le_one_of_le₀ (by exact_mod_cast (hu i).le) (by positivity)
  have hgap : 0 < 1 + δ - a*d := sub_pos.mpr hr
  obtain ⟨C,hC⟩ := exists_nat_gt (a + P)
  obtain ⟨N,hN⟩ := exists_nat_gt ((P : ℝ)*d / (1 + δ - a*d))
  refine ⟨δ/2, by linarith, r, C, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  let L := P * ⌈a * n / P⌉₊
  have hlow : a * n ≤ L := by
    dsimp [L]
    rw [Nat.cast_mul]
    exact (div_le_iff₀' hP).mp (Nat.le_ceil _)
  have hupp : (L : ℝ) ≤ a * n + P := by
    dsimp [L]
    rw [Nat.cast_mul]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ a * n / P by positivity)
    have h := mul_le_mul_of_nonneg_left hceil.le hP.le
    rwa [mul_add, mul_one, mul_div_cancel₀ _ hP.ne'] at h
  refine ⟨L, ?_, ?_, ?_⟩
  · have h : (L : ℝ) ≤ (C : ℝ) * n := by
      have h1 := mul_le_mul_of_nonneg_right hC.le (show 0 ≤ (n : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hnr hP.le
      nlinarith only [hupp, h1, h2]
    exact_mod_cast h
  · change (1+δ/2)*(n : ℝ)*ρ⁻¹ ≤ (L : ℝ)
    rw [mul_right_comm]
    exact hlow
  · rw [sieve_period_count u hu hc r L (show P ∣ L from dvd_mul_right _ _)]
    change (L : ℝ) * d ≤ (1+δ)*n
    have herr := (div_lt_iff₀ hgap).mp (hN.trans_le (Nat.cast_le.mpr hn))
    have hbound := mul_le_mul_of_nonneg_right hupp hd
    nlinarith only [herr, hbound]
