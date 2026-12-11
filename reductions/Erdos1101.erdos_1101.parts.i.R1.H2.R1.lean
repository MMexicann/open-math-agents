import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Nth

-- Reduction Erdos1101.erdos_1101.parts.i.R1.H2.R1 of step Erdos1101.erdos_1101.parts.i.R1.H2
-- Credit: @MMexicann

namespace OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1

open Filter Finset Erdos1101

-- The finite sieve and the rounding error in the target length.
def H1 : Prop := ∀ u : ℕ → ℕ, (∀ i, 1 < u i) →
    (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) →
    Summable (fun i => 1 / (u i : ℝ)) →
    (0 : ℝ) < (∏' i : ℕ, (1 - 1 / (u i : ℝ))) → ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧ ∃ r C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ L : ℕ, L ≤ C*n ∧
      (1+ε)*(n : ℝ)*(∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ ≤ (L : ℝ) ∧
      ((((Icc 1 L).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).card : ℕ) : ℝ)
        ≤ (1+δ)*n

-- For arbitrarily large scales, seek two complementary families of residues.
-- Each family only has to hit the offsets assigned to it. Indices used by
-- one family impose homogeneous conditions on the other. The prefix can
-- be used in both families, leaving only the sifted offsets to assign.
def H2 : Prop := ∀ u : ℕ → ℕ, StrictMono u → (∀ i, 1 < u i) →
    (∀ i j, i ≠ j → Nat.Coprime (u i) (u j)) →
    Summable (fun i => 1 / (u i : ℝ)) →
    ∀ m : ℕ, 2 ≤ m → (∀ᶠ n : ℕ in atTop, u n ≤ n ^ m) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r C N : ℕ, ∃ n : ℕ, N ≤ n ∧
      ∀ L : ℕ, L ≤ C*n →
      ((((Icc 1 L).filter fun j => ∀ i ∈ range r, ¬ u i ∣ j).card : ℕ) : ℝ)
        ≤ (1+δ)*n →
      ∃ W K : ℕ, n ≤ K ∧ 2*W < (∏ i ∈ range n, u i) ∧
      ∃ s t I J D : Finset ℕ, s ⊆ range K ∧ t ⊆ range K ∧ K < s.card + t.card ∧
      (∀ k ∈ s, ∃ a : ℕ, (k+1)*W ≤ a ∧ a < (k+2)*W ∧
        (∀ i ∈ J, u i ∣ a) ∧ (∀ j ∈ Icc 1 L, j ∈ D → ∃ i ∈ I, u i ∣ a+j)) ∧
      (∀ k ∈ t, ∃ b : ℕ, k*W ≤ b ∧ b < (k+1)*W ∧
        (∀ i ∈ I, u i ∣ b) ∧ (∀ j ∈ Icc 1 L, j ∉ D → ∃ i ∈ J, b ≡ j [MOD u i]))

lemma good_basic {u : ℕ → ℕ} (h : Erdos1101.IsGood u) :
    (∀ i, 1 < u i) ∧ (0 : ℝ) < ∏' i : ℕ, (1 - 1 / (u i : ℝ)) := by
  obtain ⟨k, hk⟩ := Nat.sInf_mem (Set.range_nonempty (A u))
  have hmin : A u k ≤ A u (k + 1) := by
    rw [hk]
    exact csInf_le (OrderBot.bddBelow _) (Set.mem_range_self _)
  obtain ⟨x, hx, hlarge⟩ := ((h.2.2.2 1 one_pos).and (eventually_gt_atTop (A u k))).exists
  have hsub : (0 : ℝ) ≤ (A u (k+1) : ℝ) - A u k := sub_nonneg.mpr (by exact_mod_cast hmin)
  have hpos : (0 : ℝ) < ∏' i : ℕ, (1 - 1 / (u i : ℝ)) :=
    inv_pos.mp (pos_of_mul_pos_right (hsub.trans_lt (hx k hlarge)) (by positivity))
  refine ⟨?_, hpos⟩
  intro i
  have hne : u i ≠ 1 := by
    intro hi
    exact hpos.ne' (tprod_of_exists_eq_zero ⟨i, by simp [hi]⟩)
  have hnz : u i ≠ 0 := by
    intro hi
    have hcop := h.2.1 i (i+2) (by omega)
    have he : u (i+2) = 1 := by simpa [hi, Nat.Coprime] using hcop
    have hge : i + 2 ≤ u (i+2) := h.1.id_le _
    omega
  omega

lemma good_survivors {u : ℕ → ℕ} (h : Erdos1101.IsGood u) :
    (ASet u).Infinite := by
  classical
  intro hfin
  let S : Set Nat.Primes := (fun p : Nat.Primes => p.val) ⁻¹' ASet u
  have hf : S.Finite := hfin.preimage (fun _ _ _ _ e => Subtype.ext e)
  let _ : Fintype S := hf.fintype
  apply Nat.Primes.not_summable_one_div
  apply (summable_subtype_and_compl (s := S)).mp
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  have hu := (good_basic h).1
  have hex : ∀ p : ↥(Sᶜ : Set Nat.Primes), ∃ i : ℕ, u i = p.val.val := by
    intro p
    have hnot : ¬ ∀ i, ¬ u i ∣ p.val.val := p.property
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨i, ((Nat.dvd_prime p.val.property).mp (not_not.mp hi)).resolve_left (hu i).ne'⟩
  choose f hf' using hex
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply Subtype.ext
    exact (hf' p).symm.trans ((congrArg u hpq).trans (hf' q))
  refine (h.2.2.1.comp_injective hinj).congr ?_
  intro p
  simp only [Function.comp_apply, hf']

lemma gap_bound {u : ℕ → ℕ} (h : Erdos1101.IsGood u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x L : ℕ, 0 < x → x + 1 < (∏ i ∈ Finset.range n, u i) →
      (∀ j : ℕ, 1 ≤ j → j ≤ L → ∃ i : ℕ, u i ∣ x + j) →
      (L : ℝ) < (1 + ε) * (n : ℝ) * (∏' i : ℕ, (1 - 1 / (u i : ℝ)))⁻¹ := by
  classical
  obtain ⟨hu, hD⟩ := good_basic h
  let P := fun r : ℕ => ∏ i ∈ Finset.range r, u i
  have hP : StrictMono P := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hp : 0 < P i := Finset.prod_pos fun j _ => (Nat.zero_lt_one.trans (hu j))
    have hmul := Nat.mul_lt_mul_of_pos_left (hu i) hp
    simpa [P, Finset.prod_range_succ] using hmul
  let Q := fun a => a ∈ ASet u
  have hinf : (Set.ofPred Q).Infinite := good_survivors h
  have h1 : Q 1 := fun i hd => (hu i).ne' (Nat.eq_one_of_dvd_one hd)
  obtain ⟨l, hl⟩ := (Nat.subset_range_nth (p := Q)) h1
  have h0 : Nat.nth Q 0 ≤ 1 := ((Nat.nth_monotone hinf) (Nat.zero_le l)).trans_eq hl
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h.2.2.2 ε he)
  filter_upwards [eventually_ge_atTop (B + 1)] with n hn
  intro x L hx hsize hcover
  change x + 1 < P n at hsize
  have hn' : n ≤ P n := hP.id_le n
  have ht : t u (P n - 1) ≤ n := by
    apply csSup_le
    · refine ⟨0, ?_⟩
      change (∏ i ∈ Finset.range 0, u i) ≤ P n - 1
      simp only [Finset.range_zero, Finset.prod_empty]
      omega
    · intro r hr
      change P r ≤ P n - 1 at hr
      exact hP.le_iff_le.mp (hr.trans (Nat.sub_le _ _))
  have hc : 0 < Nat.count Q (x+1) :=
    (Nat.lt_nth_iff_count_lt hinf).mpr (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hleft : A u k ≤ x :=
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (p := Q) (n := x+1)
      ((Nat.lt_succ_self k).trans_eq hk.symm))
  have hright : x+1 ≤ A u (k+1) := (Nat.count_le_iff_le_nth hinf).mp hk.le
  have ha : x + L < A u (k+1) := by
    by_contra! hle
    obtain ⟨i, hi⟩ := hcover (A u (k+1) - x) (by omega) (by omega)
    rw [Nat.add_sub_of_le (by omega : x ≤ A u (k+1))] at hi
    have hm : A u (k+1) ∈ ASet u := Nat.nth_mem_of_infinite hinf _
    exact hm i hi
  have hg : (L : ℝ) ≤ (A u (k+1) : ℝ) - A u k := by
    apply le_sub_iff_add_le.mpr
    exact_mod_cast (show L + A u k ≤ A u (k+1) by omega)
  have hbound := hB (P n - 1) (by omega) k (by omega)
  refine (hg.trans_lt hbound).trans_le ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)) (inv_pos.mpr hD).le

/-- Two families of residues occupying more bins in total than there are
available bins give a short positive translation covering the whole window. -/
lemma dispersion (u : ℕ → ℕ) (n L W K : ℕ) (s t I J D : Finset ℕ)
    (hw : 2*W < ∏ i ∈ Finset.range n, u i)
    (hs : s ⊆ Finset.range K) (ht : t ⊆ Finset.range K)
    (hc : K < s.card + t.card)
    (ha : ∀ k ∈ s, ∃ a : ℕ, (k+1)*W ≤ a ∧ a < (k+2)*W ∧
      (∀ i ∈ J, u i ∣ a) ∧ (∀ j ∈ Finset.Icc 1 L, j ∈ D → ∃ i ∈ I, u i ∣ a+j))
    (hb : ∀ k ∈ t, ∃ b : ℕ, k*W ≤ b ∧ b < (k+1)*W ∧
      (∀ i ∈ I, u i ∣ b) ∧ (∀ j ∈ Finset.Icc 1 L, j ∉ D → ∃ i ∈ J, b ≡ j [MOD u i])) :
    ∃ x : ℕ, 0 < x ∧ x+1 < (∏ i ∈ Finset.range n, u i) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ L → ∃ i : ℕ, u i ∣ x+j := by
  have hu : (s ∪ t).card ≤ K := by
    simpa using Finset.card_le_card (Finset.union_subset hs ht)
  have hi : 0 < (s ∩ t).card := by
    have := Finset.card_union_add_card_inter s t
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hi
  obtain ⟨hks, hkt⟩ := Finset.mem_inter.mp hk
  obtain ⟨a, hal, hau, haJ, hD⟩ := ha k hks
  obtain ⟨b, hbl, hbu, hbI, hDc⟩ := hb k hkt
  have hba : b < a := hbu.trans_le hal
  rw [Nat.add_mul] at hau
  refine ⟨a-b, by omega, by omega, ?_⟩
  intro j hj hL
  have hj' : j ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hj, hL⟩
  rw [show a - b + j = a + j - b by omega]
  by_cases hd : j ∈ D
  · obtain ⟨i, hiI, hi⟩ := hD j hj' hd
    exact ⟨i, ((hbI i hiI).modEq_zero_nat.trans hi.zero_modEq_nat).dvd'⟩
  · obtain ⟨i, hiJ, hi⟩ := hDc j hj' hd
    have hmod : b ≡ a + j [MOD u i] := by
      simpa only [zero_add] using (haJ i hiJ).zero_modEq_nat.add hi
    exact ⟨i, hmod.dvd'⟩

theorem main : H1 → H2 → OMA.R_Erdos1101_erdos_1101_parts_i_R1.H2 := by
  intro sieve occupy u h m hm hpoly
  obtain ⟨hu, hρ⟩ := good_basic h
  obtain ⟨δ, hδ, hocc⟩ := occupy u h.1 hu h.2.1 h.2.2.1 m hm hpoly
  obtain ⟨ε, he, r, C, hcount⟩ := sieve u hu h.2.1 h.2.2.1 hρ δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcount.and (gap_bound h he))
  obtain ⟨n, hn, families⟩ := hocc r C N
  obtain ⟨⟨L, hL, hlarge, hsmall⟩, hgap⟩ := hN n hn
  obtain ⟨W, K, _, hw, s, t, I, J, D, hs, ht, hc, ha, hb⟩ := families L hL hsmall
  obtain ⟨x, hx, hp, hall⟩ := dispersion u n L W K s t I J D hw hs ht hc ha hb
  exact (hgap x L hx hp hall).not_ge hlarge

end OMA.R_Erdos1101_erdos_1101_parts_i_R1_H2_R1
