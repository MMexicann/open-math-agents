import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic

namespace OMA.TwinPrimeBridge

open Finset Filter

lemma filtered_factor_count (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (n.primeFactorsList.filter (fun q => decide (P q))).length =
      ∑ q ∈ n.primeFactors.filter P, n.factorization q := by
  rw [← List.sum_toFinset_count_eq_length]
  simp only [List.toFinset_filter, decide_eq_true_eq, Nat.toFinset_factors]
  apply Finset.sum_congr rfl
  intro q hq
  rw [List.count_filter (p := fun t => decide (P t)) (a := q)
    (by simpa using (Finset.mem_filter.mp hq).2)]
  exact Nat.primeFactorsList_count_eq

theorem rough_prime_mod_six {p : ℕ} (hp : p.Prime) (hl : 59049 ≤ p)
    (hr : ∀ q ∈ (p + 2).primeFactors, p < q ^ 10) : p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.dvd_prime hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.dvd_prime hp).mp h
    omega
  have h3' : ¬ 3 ∣ p + 2 := fun h => by
    have hlt := hr 3 (Nat.mem_primeFactors.mpr ⟨by decide, h, by omega⟩)
    norm_num at hlt
    omega
  have hr2 : p % 6 % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)]
    exact fun h => h2 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hr3 : p % 6 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    exact fun h => h3 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hr3' : (p % 6 + 2) % 3 ≠ 0 := by
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6), ← Nat.add_mod]
    exact fun h => h3' (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hlt : p % 6 < 6 := Nat.mod_lt _ (by decide)
  interval_cases h : p % 6 <;> simp_all

lemma twin_prefix_bound (w : ℕ → ℝ) (S : ℕ → Prop) [DecidablePred S]
    (c : ℝ) (hc : 13 / 10 < c)
    (ht : ∀ᶠ X : ℕ in atTop, c * Real.log (Real.log (X : ℝ)) ≤
      ∑ p ∈ (Icc 59049 X).filter S, w p) :
    ∀ᶠ X : ℕ in atTop, (13 / 20 : ℝ) * Real.log (Real.log (X : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ p ∈ (Icc 32 X).filter S, w p := by
  let C := ∑ p ∈ (Icc 32 59048).filter S, w p
  have hlog : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hc' : 0 < c - 13 / 10 := sub_pos.mpr hc
  filter_upwards [ht, (tendsto_atTop.1 hlog) (-C / (c - 13 / 10)),
    eventually_ge_atTop (59049 : ℕ)] with X hX hC hlarge
  have hlin := (div_le_iff₀ hc').mp hC
  have hu : (Icc 32 59048).filter S ∪ (Icc 59049 X).filter S = (Icc 32 X).filter S := by
    ext p
    by_cases hs : S p <;> simp [hs] <;> omega
  have hd : Disjoint ((Icc 32 59048).filter S) ((Icc 59049 X).filter S) := by
    apply disjoint_left.2
    intro p hp hq
    have := (mem_Icc.mp (mem_filter.mp hp).1).2
    have := (mem_Icc.mp (mem_filter.mp hq).1).1
    omega
  rw [← hu, sum_union hd]
  change _ ≤ (1 / 2 : ℝ) * (C + _)
  linarith only [hlin, hX]

end OMA.TwinPrimeBridge

open OMA.TwinPrimeBridge

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R1.H1 := by
  intro c hc htail
  classical
  let S (p : ℕ) := p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, p < q ^ 10
  let w (p : ℕ) : ℝ := (Real.log (p : ℝ) / (p : ℝ)) *
    (1 - (1 / 2 : ℝ) * ((∑ q ∈ (p + 2).primeFactors.filter (fun q => q ^ 5 ≤ p ^ 2),
      (p + 2).factorization q : ℕ) : ℝ))
  have tail : ∀ᶠ X : ℕ in Filter.atTop, c * Real.log (Real.log (X : ℝ)) ≤
      ∑ p ∈ (Finset.Icc 59049 X).filter S, w p := by
    filter_upwards [htail] with X hX
    refine le_trans hX (le_of_eq ?_)
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, S]
    constructor
    · rintro ⟨hp, hprime, _, hrough⟩
      exact ⟨hp, hprime, hrough⟩
    · rintro ⟨hp, hprime, hrough⟩
      exact ⟨hp, hprime, rough_prime_mod_six hprime hp.1 hrough, hrough⟩
  filter_upwards [twin_prefix_bound w S c hc tail] with X hX
  refine le_trans hX (le_of_eq ?_)
  rw [Finset.mul_sum]
  simp only [← Nat.mem_primeFactors_iff_mem_primeFactorsList]
  apply Finset.sum_congr rfl
  intro p _
  rw [filtered_factor_count]
  dsimp only [w]
  ring
