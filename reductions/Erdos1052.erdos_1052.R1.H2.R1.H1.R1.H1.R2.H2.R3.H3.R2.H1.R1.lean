import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R2

-- Credit: @MMexicann

open Finset

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R2_H1_R1

-- Only Mersenne primes need to be counted, independently of the size of n.
def H1 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 42 ≤ n.factorization 3 → n.factorization 3 ≤ 4094 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    (n.primeFactors.filter (fun p => p + 1 = 2 ^ (p + 1).factorization 2)).card ≤ M

-- In the chains below, the odd part of each successor is one prime.
-- All vertices are 1 modulo 3 and each two-adic exponent is odd.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 42 ≤ n.factorization 3 → n.factorization 3 ≤ 4094 →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    ∀ L : ℕ, ∀ x : ℕ → ℕ,
      (∀ i ≤ L, x i ∈ n.primeFactors ∧ x i % 3 = 1) →
      (∀ i < L, ∃ t : ℕ, Odd t ∧ x i + 1 = 2 ^ t * x (i+1)) → L ≤ D

-- Disjoint child sets give at most as many branching vertices as leaves.
lemma exit_bound {P : Finset ℕ} (C : ℕ → Finset ℕ)
    (hsub : ∀ p ∈ P, C p ⊆ P) (hdisj : (P : Set ℕ).PairwiseDisjoint C) :
    (P.filter (fun p => (C p).card ≠ 1)).card ≤
      2 * (P.filter (fun p => (C p).card = 0)).card := by
  have htotal : (∑ p ∈ P, (C p).card) ≤ P.card := by
    rw [← card_biUnion hdisj]
    apply card_le_card
    intro q hq
    obtain ⟨p, hp, hq⟩ := mem_biUnion.mp hq
    exact hsub p hp hq
  have hcount :
      (∑ p ∈ P, (1 + if (C p).card ≠ 1 then 1 else 0)) ≤
      ∑ p ∈ P, ((C p).card + 2 * (if (C p).card = 0 then 1 else 0)) := by
    apply sum_le_sum
    intro p _
    split_ifs <;> omega
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
    sum_boole, Nat.cast_id] at hcount
  omega

lemma odd_shift {p q t : ℕ} (hp : p % 3 = 1) (hq : q % 3 = 1)
    (he : p + 1 = 2 ^ t * q) : Odd t := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | h
  · have hpow : 2 ^ (k + k) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    have h := congrArg (fun z : ℕ => z % 3) he
    change (p + 1) % 3 = (2 ^ (k + k) * q) % 3 at h
    rw [Nat.add_mod, Nat.mul_mod, hp, hq, hpow] at h
    contradiction
  · exact h

lemma simple_of_dvd {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hd : q ∣ m) (hs : ¬ q ^ 2 ∣ m) : m.factorization q = 1 := by
  have lo := hq.factorization_pos_of_dvd hm hd
  have hi : ¬ 2 ≤ m.factorization q := mt (hq.pow_dvd_iff_le_factorization hm).mpr hs
  omega

lemma no_square {n q : ℕ}
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
    ¬ q ^ 2 ∣ 2 * n := by
  have hc : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr
    (fun h => hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one))
  intro h
  exact hq3 ((hr q).mp ⟨hq, hq2, (hc.pow_left 2).dvd_of_dvd_mul_left h⟩)

lemma shift_original {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {S : Finset ℕ} (hs : S ⊆ (n.primeFactors.erase 2).filter (fun p => p ≠ 3)) :
    (∏ p ∈ S, (p+1)) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  have he : (∏ p ∈ S, (p + 1)) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨hp', hp3⟩ := mem_filter.mp (hs hp)
    obtain ⟨hp2, hmem⟩ := mem_erase.mp hp'
    obtain ⟨hpp, hd, hn0⟩ := Nat.mem_primeFactors.mp hmem
    have hs' : ¬ p ^ 2 ∣ n := fun h => hp3 ((hr p).mp ⟨hpp, hp2, h⟩)
    rw [simple_of_dvd hn0 hpp hd hs', pow_one, add_comm]
  rw [he]
  exact prod_dvd_prod_of_subset _ _ _ (fun p hp => (mem_erase.mp (mem_filter.mp (hs hp)).1).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R2.lean#L112-L143 (via LTS Wiki)
theorem card_of_bounded_chains (S : Finset ℕ) (d : ℕ → ℕ) (L : ℕ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, d x ∈ S → d x = d y → x = y)
    (depth : ∀ x ∈ S, ∃ n ≤ L, d^[n] x ∉ S) :
    S.card ≤ (L+1) * (S.filter (fun q => d q ∉ S)).card := by
  classical
  let E := S.filter (fun q => d q ∉ S)
  let parent (y : ℕ) := if h : ∃ x ∈ S, d x = y then h.choose else y
  have back {x : ℕ} (hx : x ∈ S) (hd : d x ∈ S) : parent (d x) = x := by
    have h : ∃ t ∈ S, d t = d x := ⟨x, hx, rfl⟩
    rw [show parent (d x) = h.choose by simp [parent, h]]
    exact inj _ h.choose_spec.1 _ hx (by rwa [h.choose_spec.2]) h.choose_spec.2
  have reach (n : ℕ) : ∀ x ∈ S, d^[n] x ∉ S →
      ∃ k ≤ n, ∃ e ∈ E, parent^[k] e = x := by
    induction n with
    | zero => intro x hx he; exact False.elim (he hx)
    | succ n ih =>
      intro x hx he
      by_cases hd : d x ∈ S
      · obtain ⟨k, hk, e, heE, hback⟩ := ih _ hd (by
          simpa only [Function.iterate_succ_apply] using he)
        refine ⟨k+1, by omega, e, heE, ?_⟩
        rw [Function.iterate_succ_apply', hback, back hx hd]
      · exact ⟨0, Nat.zero_le _, x, Finset.mem_filter.mpr ⟨hx, hd⟩, rfl⟩
  let intervals := Finset.range (L+1) ×ˢ E
  have sub : S ⊆ intervals.image (fun pair => parent^[pair.1] pair.2) := by
    intro x hx
    obtain ⟨n, hn, he⟩ := depth x hx
    obtain ⟨k, hk, e, heE, eq⟩ := reach n x hx he
    exact Finset.mem_image.mpr ⟨(k,e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), heE⟩, eq⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans
    (by simp [intervals, E]))

lemma third_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {P : Finset ℕ} (hP : P = (n.primeFactors.erase 2).filter (fun p => p ≠ 3)) :
    (P.filter (fun p => p % 3 ≠ 1)).card ≤ n.factorization 3 := by
  let T := P.filter (fun p => p % 3 ≠ 1)
  have hdiv : 3 ^ T.card ∣ 2 * n := by
    have hsub : T ⊆ (n.primeFactors.erase 2).filter (fun p => p ≠ 3) := by
      rw [← hP]
      exact filter_subset _ _
    apply dvd_trans _ (shift_original hn hr hsub)
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    have hmod := (mem_filter.mp hp).2
    obtain ⟨he, hne⟩ := mem_filter.mp (hsub hp)
    have hpp := Nat.prime_of_mem_primeFactors (mem_erase.mp he).2
    have hnot : ¬ 3 ∣ p := fun h =>
      hne (((Nat.dvd_prime hpp).mp h).resolve_left (by decide)).symm
    omega
  have hcancel := (show Nat.Coprime 3 2 by decide).pow_left T.card
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp
    (hcancel.dvd_of_dvd_mul_left hdiv)

lemma shift_factors {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {P : Finset ℕ} (hP : P = (n.primeFactors.erase 2).filter (fun p => p ≠ 3))
    (hp : p ∈ P) (hmod : p % 3 = 1) :
    (p+1).primeFactors.erase 2 ⊆ P ∧
      p + 1 = 2 ^ (p+1).factorization 2 * ∏ q ∈ (p+1).primeFactors.erase 2, q := by
  subst P
  have hdiv : p + 1 ∣ 2 * n := by
    simpa using shift_original hn hr (S := {p}) (singleton_subset_iff.mpr hp)
  have hfacts : ∀ q ∈ (p+1).primeFactors.erase 2,
      q ∈ (n.primeFactors.erase 2).filter (fun p => p ≠ 3) ∧ (p+1).factorization q = 1 := by
    intro q hq
    obtain ⟨hq2, hmem⟩ := mem_erase.mp hq
    obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hmem
    have hq3 : q ≠ 3 := by
      rintro rfl
      omega
    have hnot : ¬ q ∣ 2 := fun h => hq2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hprime.ne_one)
    have hd' := (hprime.dvd_mul.mp (hd.trans hdiv)).resolve_left hnot
    exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr
      ⟨hprime, hd', hn.2.ne'⟩⟩, hq3⟩, simple_of_dvd hn0 hprime hd
      (fun h => no_square hr hprime hq2 hq3 (h.trans hdiv))⟩
  refine ⟨fun q hq => (hfacts q hq).1, ?_⟩
  obtain ⟨hp2, hpm⟩ := mem_erase.mp (mem_filter.mp hp).1
  have hodd := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
  have h2 : 2 ∈ (p+1).primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by obtain ⟨k, hk⟩ := hodd; omega, by omega⟩
  calc
    p + 1 = ∏ q ∈ (p+1).primeFactors, q ^ (p+1).factorization q :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ = _ := by
      rw [← mul_prod_erase _ _ h2]
      congr 1
      exact prod_congr rfl fun q hq => by rw [(hfacts q hq).2, pow_one]

-- Cut at vertices congruent to 2 modulo 3 and at each branch point.
-- The remaining runs use only the single-prime transitions in H2.
lemma bound_by_runs {P : Finset ℕ} (h1 : 1 ∉ P) (C : ℕ → Finset ℕ)
    (hsub : ∀ p ∈ P, C p ⊆ P) (hdisj : (P : Set ℕ).PairwiseDisjoint C)
    (hshift : ∀ p ∈ P, (C p).card = 1 →
      p % 3 = 1 ∧ p + 1 = 2 ^ (p+1).factorization 2 * ∏ q ∈ C p, q)
    (D : ℕ) (hD : ∀ L : ℕ, ∀ x : ℕ → ℕ,
      (∀ i ≤ L, x i ∈ P ∧ x i % 3 = 1) →
      (∀ i < L, ∃ t : ℕ, Odd t ∧ x i + 1 = 2 ^ t * x (i+1)) → L ≤ D) :
    P.card ≤ (D + 3) * (2 * (P.filter (fun p => (C p).card = 0)).card) := by
  let d := fun p => if (C p).card = 1 then ∏ q ∈ C p, q else 1
  have hsingle : ∀ p, d p ∈ P → (C p).card = 1 := by
    intro p hp
    by_contra he
    exact h1 (by simpa [d, he] using hp)
  have hmem : ∀ p, (C p).card = 1 → d p ∈ C p := by
    intro p hp
    obtain ⟨q, hq⟩ := card_eq_one.mp hp
    simp [d, hq]
  have hinj : ∀ x ∈ P, ∀ y ∈ P, d x ∈ P → d x = d y → x = y := by
    intro x hx y hy hd he
    by_contra hne
    have hx' := hmem x (hsingle x hd)
    rw [he] at hx' hd
    exact disjoint_left.mp (hdisj hx hy hne) hx' (hmem y (hsingle y hd))
  have hdepth : ∀ x ∈ P, ∃ i ≤ D+2, d^[i] x ∉ P := by
    intro x _
    by_contra! hstay
    let z := fun i : ℕ => d^[i] x
    have hz : ∀ i ≤ D+1, z i ∈ P ∧ z i % 3 = 1 ∧
        z i + 1 = 2 ^ (z i + 1).factorization 2 * z (i+1) := by
      intro i hi
      have hnext : z (i+1) = d (z i) := Function.iterate_succ_apply' d i x
      have hi' : z i ∈ P := hstay i (by omega)
      have hc := hsingle (z i) (hnext ▸ (show z (i+1) ∈ P from hstay (i+1) (by omega)))
      obtain ⟨hm, he⟩ := hshift (z i) hi' hc
      refine ⟨hi', hm, ?_⟩
      rw [hnext]
      simpa only [d, ite_eq_left hc] using he
    have hlen : D+1 ≤ D := by
      refine hD (D+1) z (fun i hi => ⟨(hz i hi).1, (hz i hi).2.1⟩) ?_
      intro i hi
      obtain ⟨_, hm, he⟩ := hz i hi.le
      exact ⟨_, odd_shift hm (hz (i+1) hi).2.1 he, he⟩
    omega
  refine (card_of_bounded_chains P d (D+2) hinj hdepth).trans
    (Nat.mul_le_mul_left _ (le_trans (card_le_card ?_) (exit_bound C hsub hdisj)))
  intro p hp
  obtain ⟨hp, hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, fun hc => hd (hsub p hp (hmem p hc))⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R2.H1 := by
  rintro ⟨M, hM⟩ ⟨D, hD⟩
  refine ⟨(D+3) * (2 * (M + 4094)), ?_⟩
  intro n hn hr hmod hlo hhi h5 h5n _ _ _
  let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
  let C := fun p : ℕ => if p % 3 = 1 then (p+1).primeFactors.erase 2 else ∅
  have hP : P ⊆ n.primeFactors := fun _ h => (mem_erase.mp (mem_filter.mp h).1).2
  have hone : 1 ∉ P := fun h => Nat.not_prime_one (Nat.prime_of_mem_primeFactors (hP h))
  have hsub : ∀ p ∈ P, C p ⊆ P := by
    intro p hp
    by_cases hm : p % 3 = 1
    · simpa only [C, ite_eq_left hm] using (shift_factors hn hr (P := P) rfl hp hm).1
    · simp [C, hm]
  have hdvd : ∀ p q, q ∈ C p → q ∣ p+1 := by
    intro p q hq
    by_cases hm : p % 3 = 1
    · simp only [C, ite_eq_left hm] at hq
      exact Nat.dvd_of_mem_primeFactors (mem_erase.mp hq).2
    · simp [C, hm] at hq
  have hdisj : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp r hr' hne
    refine disjoint_left.mpr ?_
    intro q hq hq'
    have hqP := hsub p hp hq
    obtain ⟨hqe, hq3⟩ := mem_filter.mp hqP
    obtain ⟨hq2, hqn⟩ := mem_erase.mp hqe
    have hpair : ({p, r} : Finset ℕ) ⊆ P := by
      exact insert_subset hp (singleton_subset_iff.mpr hr')
    have hprod := shift_original hn hr hpair
    rw [prod_pair hne] at hprod
    apply no_square hr (Nat.prime_of_mem_primeFactors hqn) hq2 hq3
    rw [sq]
    exact (mul_dvd_mul (hdvd p q hq) (hdvd r q hq')).trans hprod
  have hshift : ∀ p ∈ P, (C p).card = 1 →
      p % 3 = 1 ∧ p + 1 = 2 ^ (p+1).factorization 2 * ∏ q ∈ C p, q := by
    intro p hp hc
    by_cases hm : p % 3 = 1
    · refine ⟨hm, ?_⟩
      simpa only [C, ite_eq_left hm] using (shift_factors hn hr (P := P) rfl hp hm).2
    · simp [C, hm] at hc
  have hleaf : (P.filter (fun p => (C p).card = 0)).card ≤ M + 4094 := by
    let A := n.primeFactors.filter (fun p => p + 1 = 2 ^ (p+1).factorization 2)
    let B := P.filter (fun p => p % 3 ≠ 1)
    have hA : A.card ≤ M := hM n hn hr hmod hlo hhi h5 h5n
    have hB : B.card ≤ 4094 := (third_budget hn hr (P := P) rfl).trans hhi
    refine (card_le_card ?_).trans ((card_union_le A B).trans (Nat.add_le_add hA hB))
    intro p hp
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    by_cases hm : p % 3 = 1
    · apply mem_union_left
      refine mem_filter.mpr ⟨hP hp, ?_⟩
      have he := (shift_factors hn hr (P := P) rfl hp hm).2
      have hempty : (p+1).primeFactors.erase 2 = ∅ := by
        simpa only [C, ite_eq_left hm] using card_eq_zero.mp hc
      simpa only [hempty, prod_empty, mul_one] using he
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, hm⟩)
  -- The estimate actually covers every prime divisor except 2 and 3.
  have hall : P.card ≤ (D+3) * (2 * (M + 4094)) := by
    refine (bound_by_runs hone C hsub hdisj hshift D ?_).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hleaf))
    intro L x hx he
    exact hD n hn hr hmod hlo hhi h5 h5n L x
      (fun i hi => ⟨hP (hx i hi).1, (hx i hi).2⟩) he
  exact (card_le_card (filter_subset _ P)).trans hall

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H3_R2_H1_R1
