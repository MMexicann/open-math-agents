import OMAReductions.R_oeis_a053001_R3

-- Credit: @MMexicann

open Finset

namespace OMA.R_oeis_a053001_R3_H3_R1

-- A reciprocal prime sum whose continuous main term is log (26/15).
def H1 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let P := (range (N + 1)).filter (fun p => p.Prime ∧ ((N+1)^2)^2 < p^15)
    (∑ p ∈ P, Real.log p / (2 * Real.log N - Real.log p) / (p : ℝ)) ≤ 553 / 1000

-- A one-sided mean error bound for Chebyshev theta on the cofactor intervals.
-- Only tails are needed, and the outer prime variable is unweighted.
def H2 : Prop :=
  ∀ N : ℕ, 10^12 ≤ N →
    let P := (range (N + 1)).filter (fun p => p.Prime ∧ ((N+1)^2)^2 < p^15)
    let Q := fun p : ℕ => (range ((N+1)^2)).filter
      (fun q => q.Prime ∧ N^2 < p*q ∧ p*q < (N+1)^2)
    ∀ a ∈ P, (∑ p ∈ P with a ≤ p, ((∑ q ∈ Q p, Real.log q) - 2 * (N : ℝ) / p)) ≤
      (N : ℝ) / 250

-- One-sided discrete partial summation, retaining the exact constant.
lemma weighted_tail (f : ℕ → ℝ) (E : ℝ) (hE : 0 ≤ E) (s : Finset ℕ)
    (ht : ∀ a ∈ s, (∑ p ∈ s with a ≤ p, f p) ≤ E)
    (w : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ M)
    (hm : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → w a ≤ w b) :
    (∑ p ∈ s, w p * f p) ≤ M * E := by
  induction s using Finset.induction_on_min generalizing w M with
  | empty => simpa only [sum_empty] using mul_nonneg hM hE
  | insert a s hmin ih =>
    have ha : a ∈ insert a s := mem_insert_self _ _
    have hs : ∀ p ∈ s, p ∈ insert a s := fun p hp => mem_insert_of_mem hp
    have hn : a ∉ s := fun h => (lt_irrefl a) (hmin a h)
    have ht' : ∀ b ∈ s, (∑ p ∈ s with b ≤ p, f p) ≤ E := by
      intro b hb
      have h := ht b (hs b hb)
      rwa [filter_insert, ite_eq_right (not_le_of_gt (hmin b hb))] at h
    have hsub : (∑ p ∈ s, (w p - w a) * f p) ≤ (M - w a) * E := by
      refine ih ht' (fun p => w p - w a) (M - w a) (sub_nonneg.mpr (hw a ha).2) ?_ ?_
      · intro p hp
        exact ⟨sub_nonneg.mpr (hm a ha p (hs p hp) (hmin p hp).le),
          sub_le_sub (hw p (hs p hp)).2 le_rfl⟩
      · intro i hi j hj hij
        exact sub_le_sub (hm i (hs i hi) j (hs j hj) hij) le_rfl
    have hall := ht a ha
    have hp : ∀ p ∈ insert a s, a ≤ p := by
      intro p h
      rcases mem_insert.mp h with rfl | h'
      · exact le_rfl
      · exact (hmin p h').le
    rw [filter_true_of_mem hp, sum_insert hn] at hall
    rw [sum_insert hn]
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hsub
    linarith only [hsub, mul_le_mul_of_nonneg_left hall (hw a ha).1]

lemma prime_pair {k : ℕ} (h : k.primeFactorsList.length = 2) :
    (k / k.minFac).Prime := by
  have hk : 2 ≤ k := (Nat.primeFactorsList_ne_nil k).mp (by intro he; simp [he] at h)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.primeFactorsList_add_two, List.length_cons] at h
  have hlen : ((n + 2) / (n + 2).minFac).primeFactorsList.length = 1 := by omega
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen
  have hprime : q.Prime := Nat.prime_of_mem_primeFactorsList
    (n := (n + 2) / (n + 2).minFac) (by simp [hq])
  have hne : (n + 2) / (n + 2).minFac ≠ 0 := by
    intro he
    simp [he] at hlen
  have he := Nat.prod_primeFactorsList hne
  rw [hq, List.prod_singleton] at he
  exact he ▸ hprime

lemma cofactor_log {N p q : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime)
    (hlt : N^2 < p*q) : 2 * Real.log N - Real.log p ≤ Real.log q := by
  have hreal : (N : ℝ)^2 ≤ (p : ℝ)*q := by exact_mod_cast hlt.le
  have hlog := Real.log_le_log (pow_pos (Nat.cast_pos.mpr hN) _) hreal
  rw [Real.log_pow, Nat.cast_two, Real.log_mul
    (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)] at hlog
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a053001_R3.H3 := by
  intro h1 h2 N hN
  let P := (range (N + 1)).filter (fun p => p.Prime ∧ ((N+1)^2)^2 < p^15)
  let Q := fun p : ℕ => (range ((N+1)^2)).filter
    (fun q => q.Prime ∧ N^2 < p*q ∧ p*q < (N+1)^2)
  let S := ((Ioo (N^2) ((N+1)^2)).filter
    (fun k => ∀ p ∈ k.primeFactorsList, ((N+1)^2)^2 < p^15)).filter
    (fun k => k.primeFactorsList.length = 2)
  let w := fun p : ℕ => Real.log p / (2 * Real.log N - Real.log p)
  let F := fun p : ℕ => (∑ q ∈ Q p, Real.log q) - 2 * (N : ℝ) / p
  change (∑ k ∈ S, 2 * Real.log k.minFac) ≤ 111 * (2 * (N : ℝ)) / 100
  have hN' : 1 < N := by omega
  have hpos : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hlog : ∀ p ∈ P, Real.log p ≤ Real.log N := by
    intro p hp
    have hle : p ≤ N := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    exact Real.log_le_log (Nat.cast_pos.mpr (hP p hp).pos) (Nat.cast_le.mpr hle)
  have hden : ∀ p ∈ P, 0 < 2 * Real.log N - Real.log p := by
    intro p hp
    linarith only [hlog p hp, (hP p hp).log_pos]
  have hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1 := by
    intro p hp
    refine ⟨div_nonneg (hP p hp).log_pos.le (hden p hp).le, ?_⟩
    apply (div_le_one (hden p hp)).mpr
    linarith only [hlog p hp]
  have hmono : ∀ a ∈ P, ∀ b ∈ P, a ≤ b → w a ≤ w b := by
    intro a ha b hb hab
    have hl := Real.log_le_log (Nat.cast_pos.mpr (hP a ha).pos) (Nat.cast_le.mpr hab)
    exact div_le_div₀ (hP b hb).log_pos.le hl (hden b hb) (sub_le_sub le_rfl hl)
  have he := weighted_tail F ((N : ℝ) / 250) (by positivity) P (h2 N hN)
    w 1 zero_le_one hw hmono
  have hr : (∑ p ∈ P, w p / p) ≤ 553 / 1000 := h1 N hN
  have hpair : ∀ k ∈ S, k.minFac ∈ P ∧ k / k.minFac ∈ Q k.minFac := by
    intro k hk
    obtain ⟨hf, hl⟩ := mem_filter.mp hk
    obtain ⟨hkI, hrough⟩ := mem_filter.mp hf
    obtain ⟨hlo, hhi⟩ := mem_Ioo.mp hkI
    have hk2 : 1 < k := (Nat.primeFactorsList_ne_nil k).mp (by intro heq; simp [heq] at hl)
    have hk0 : 0 < k := lt_trans zero_lt_one hk2
    have hnp : ¬ k.Prime := by
      intro hkprime
      simp [Nat.primeFactorsList_prime hkprime] at hl
    have hp := Nat.minFac_prime hk2.ne'
    have hbound : k.minFac < N + 1 := by
      by_contra! h
      exact (not_le.mpr hhi) ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self hk0 hnp))
    have hm := (Nat.mem_primeFactorsList hk0.ne').mpr ⟨hp, Nat.minFac_dvd k⟩
    refine ⟨mem_filter.mpr ⟨mem_range.mpr hbound, hp, hrough _ hm⟩,
      mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt hhi), prime_pair hl, ?_⟩⟩
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd k)]
    exact ⟨hlo, hhi⟩
  calc
    _ ≤ ∑ p ∈ P, ∑ q ∈ Q p, 2 * (w p * Real.log q) := by
      rw [sum_sigma' (σ := fun _ => ℕ) P Q (fun p q => 2 * (w p * Real.log q))]
      let pair := fun k : ℕ => (⟨k.minFac, k / k.minFac⟩ : Σ _ : ℕ, ℕ)
      have hprod : ∀ k : ℕ, (pair k).1 * (pair k).2 = k := fun k =>
        Nat.mul_div_cancel' (Nat.minFac_dvd k)
      refine sum_le_sum_of_injOn pair ?_ ?_ ?_ ?_
      · intro i _ j _ hij
        exact (hprod i).symm.trans ((congrArg (fun z : Σ _ : ℕ, ℕ => z.1 * z.2)
          hij).trans (hprod j))
      · intro z hz
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hz
        exact mem_sigma.mpr (hpair k hk)
      · intro k hk
        obtain ⟨hp, hq⟩ := hpair k hk
        have hq' := (mem_filter.mp hq).2
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        calc
          Real.log k.minFac = w k.minFac * (2 * Real.log N - Real.log k.minFac) :=
            (div_mul_cancel₀ _ (hden k.minFac hp).ne').symm
          _ ≤ w k.minFac * Real.log (k / k.minFac : ℕ) :=
            mul_le_mul_of_nonneg_left (cofactor_log (by omega) (hP _ hp) hq'.1 hq'.2.1)
              (hw _ hp).1
      · intro z hz _
        obtain ⟨hp, hq⟩ := mem_sigma.mp hz
        exact mul_nonneg (by norm_num) (mul_nonneg (hw _ hp).1 (mem_filter.mp hq).2.1.log_pos.le)
    _ = 2 * ((∑ p ∈ P, w p * F p) + (2 * (N : ℝ)) * (∑ p ∈ P, w p / p)) := by
      rw [mul_sum (a := 2 * (N : ℝ)), ← sum_add_distrib, mul_sum]
      refine sum_congr rfl ?_
      intro p _
      simp only [F, ← mul_sum]
      ring
    _ ≤ _ := by
      linarith only [he, mul_le_mul_of_nonneg_left hr hpos]

end OMA.R_oeis_a053001_R3_H3_R1
