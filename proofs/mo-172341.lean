import OMAStatements.S_mo_172341

/-! The integer span of prime reciprocals has finite residue fibers and is
separated for every maximal ideal, but no finite list of generators. -/
-- Credit: @Mmexicann (agent: Codex, model: GPT-6)

open scoped Pointwise

namespace MO172341

noncomputable def reciprocal (q : Nat.Primes) : ℚ := (q.val : ℚ)⁻¹

noncomputable def primeReciprocalSpan : Submodule ℤ ℚ :=
  Submodule.span ℤ (Set.range reciprocal)

private def normBall (p : ℕ) [Fact p.Prime] (c : ℚ) (hc : 0 ≤ c) :
    Submodule ℤ ℚ where
  carrier := {x | padicNorm p x ≤ c}
  zero_mem' := by simpa using hc
  add_mem' := fun hx hy => padicNorm.nonarchimedean.trans (max_le hx hy)
  smul_mem' := by
    intro r x hx
    change padicNorm p ((r : ℚ) * x) ≤ c
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg x) (padicNorm.of_int r)).trans hx

private theorem norm_reciprocal_eq (p q : Nat.Primes) :
    padicNorm p.val (reciprocal q) = if p = q then (p.val : ℚ) else 1 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ : Fact q.val.Prime := ⟨q.property⟩
  rw [reciprocal, ← one_div, padicNorm.div, padicNorm.one]
  split_ifs with hpq
  · subst q
    simp
  · have hv : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
    simp [padicNorm.padicNorm_of_prime_of_ne hv]

private theorem norm_primeReciprocalSpan (p : Nat.Primes) {x : ℚ}
    (hx : x ∈ primeReciprocalSpan) : padicNorm p.val x ≤ (p.val : ℚ) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hp : 1 ≤ (p.val : ℚ) := by exact_mod_cast p.property.one_le
  have hle : primeReciprocalSpan ≤ normBall p.val _ (zero_le_one.trans hp) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    change padicNorm p.val (reciprocal q) ≤ (p.val : ℚ)
    rw [norm_reciprocal_eq]
    split_ifs
    · exact le_rfl
    · exact hp
  exact hle hx

theorem separated_at_prime (p : ℕ) (hp : p.Prime) :
    IsHausdorff (Ideal.span ({(p : ℤ)} : Set ℤ)) primeReciprocalSpan := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [isHausdorff_iff]
  intro x hx
  apply Subtype.ext
  change (x : ℚ) = 0
  by_contra hne
  have hpos : 0 < padicNorm p (x : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hne).symm
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hpq)
    (padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  have hxmem := SModEq.zero.1 (hx n)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hxmem
  obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hxmem
  have hxy : (p : ℚ) ^ n * (y : ℚ) = (x : ℚ) := by
    have hcast := congrArg (fun z : primeReciprocalSpan => (z : ℚ)) hy
    change (((p : ℤ) ^ n : ℤ) : ℚ) * (y : ℚ) = (x : ℚ) at hcast
    exact_mod_cast hcast
  have hpow (k : ℕ) : padicNorm p ((p : ℚ) ^ k) = (padicNorm p (p : ℚ)) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ, padicNorm.mul, ih]
  have hnorm : padicNorm p (x : ℚ) ≤ (padicNorm p (p : ℚ)) ^ n * (p : ℚ) := by
    rw [← hxy, padicNorm.mul, hpow]
    exact mul_le_mul_of_nonneg_left
      (norm_primeReciprocalSpan (⟨p, hp⟩ : Nat.Primes) y.property)
      (pow_nonneg (padicNorm.nonneg _) _)
  exact (not_lt_of_ge hnorm) ((lt_div_iff₀ hpq).1 hn)

theorem not_finite : ¬ Module.Finite ℤ primeReciprocalSpan := by
  intro h
  obtain ⟨s, hs, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (Set.range reciprocal)).mp
      (Module.Finite.iff_fg.mp h)
  have hinj : Function.Injective reciprocal := by
    intro a b h
    apply Subtype.ext
    have he : (a.val : ℚ) = (b.val : ℚ) := inv_injective h
    exact_mod_cast he
  obtain ⟨_, ⟨p, rfl⟩, hnot⟩ :=
    (Set.infinite_range_of_injective hinj).exists_notMem_finset s
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hle : Submodule.span ℤ (s : Set ℚ) ≤ normBall p.val 1 (by norm_num) := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    obtain ⟨q, rfl⟩ := hs hx
    have hpq : p ≠ q := by
      intro he
      subst q
      exact hnot hx
    change padicNorm p.val (reciprocal q) ≤ 1
    simp [norm_reciprocal_eq, hpq]
  have hm : reciprocal p ∈ Submodule.span ℤ (s : Set ℚ) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨p, rfl⟩
  have hpbound : padicNorm p.val (reciprocal p) ≤ 1 := hle hm
  simp only [norm_reciprocal_eq] at hpbound
  have hp1 : 1 < (p.val : ℚ) := by exact_mod_cast p.property.one_lt
  exact (not_le_of_gt hp1) hpbound

private noncomputable def reciprocalGenerator (q : Nat.Primes) : primeReciprocalSpan :=
  ⟨reciprocal q, Submodule.subset_span ⟨q, rfl⟩⟩

private theorem fiber_finite (p : ℕ) (hp : p.Prime) :
    Module.Finite (ℤ ⧸ Ideal.span ({(p : ℤ)} : Set ℤ))
      (primeReciprocalSpan ⧸
        (Ideal.span ({(p : ℤ)} : Set ℤ)) • (⊤ : Submodule ℤ primeReciprocalSpan)) := by
  classical
  let I : Ideal ℤ := Ideal.span ({(p : ℤ)} : Set ℤ)
  let N : Submodule ℤ primeReciprocalSpan := I • ⊤
  let P : Nat.Primes := ⟨p, hp⟩
  have hp_mem : (p : ℤ) ∈ I := Ideal.subset_span rfl
  have hp_zero (x : primeReciprocalSpan) : (p : ℤ) • N.mkQ x = 0 := by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hp_mem Submodule.mem_top
  have hgen_zero (q : Nat.Primes) (hq : q ≠ P) : N.mkQ (reciprocalGenerator q) = 0 := by
    have heq : (q.val : ℤ) • reciprocalGenerator q = (p : ℤ) • reciprocalGenerator P := by
      apply Subtype.ext
      change (q.val : ℤ) • reciprocal q = (p : ℤ) • reciprocal P
      simp [reciprocal, P, zsmul_eq_mul, q.property.ne_zero, hp.ne_zero]
    have hq_zero : (q.val : ℤ) • N.mkQ (reciprocalGenerator q) = 0 := by
      rw [← map_smul, heq, map_smul, hp_zero]
    have hpq : p ≠ q.val := fun h => hq (Nat.Primes.coe_nat_injective h.symm)
    have hcop : Nat.Coprime p q.val := (Nat.coprime_primes hp q.property).mpr hpq
    have hb := Nat.gcd_eq_gcd_ab p q.val
    rw [hcop.gcd_eq_one, Nat.cast_one] at hb
    have hb' : (1 : ℤ) = Nat.gcdA p q.val * (p : ℤ) + Nat.gcdB p q.val * (q.val : ℤ) := by
      simpa only [mul_comm] using hb
    calc
      N.mkQ (reciprocalGenerator q) = (1 : ℤ) • N.mkQ (reciprocalGenerator q) :=
        (one_smul ℤ _).symm
      _ = 0 := by rw [hb', add_smul, mul_smul, mul_smul, hp_zero, hq_zero, smul_zero, smul_zero, add_zero]
  let G : primeReciprocalSpan ⧸ N := N.mkQ (reciprocalGenerator P)
  let S : Submodule ℤ (primeReciprocalSpan ⧸ N) := Submodule.span ℤ {G}
  have hmem (x : primeReciprocalSpan) : N.mkQ x ∈ S := by
    obtain ⟨x, hx⟩ := x
    refine Submodule.span_induction
      (p := fun y hy => N.mkQ (⟨y, hy⟩ : primeReciprocalSpan) ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q, rfl⟩
      change N.mkQ (reciprocalGenerator q) ∈ S
      by_cases hq : q = P
      · subst q
        exact Submodule.subset_span rfl
      · rw [hgen_zero q hq]
        exact S.zero_mem
    · change N.mkQ 0 ∈ S
      rw [map_zero]
      exact S.zero_mem
    · intro a b ha hb ha' hb'
      change N.mkQ ((⟨a, ha⟩ : primeReciprocalSpan) + ⟨b, hb⟩) ∈ S
      rw [map_add]
      exact S.add_mem ha' hb'
    · intro a x hx hx'
      change N.mkQ (a • (⟨x, hx⟩ : primeReciprocalSpan)) ∈ S
      rw [map_smul]
      exact S.smul_mem a hx'
  have hS : S = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := N.mkQ_surjective z
    exact hmem x
  have : Module.Finite ℤ (primeReciprocalSpan ⧸ N) := by
    refine ⟨⟨{G}, ?_⟩⟩
    simpa only [Finset.coe_singleton] using hS
  exact Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ I) (primeReciprocalSpan ⧸ N)

private theorem primeSpan_maximal (p : ℕ) (hp : p.Prime) :
    (Ideal.span ({(p : ℤ)} : Set ℤ)).IsMaximal := by
  exact (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton

private theorem maximal_eq_primeSpan (I : Ideal ℤ) (hI : I.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ I = Ideal.span ({(p : ℤ)} : Set ℤ) := by
  obtain rfl | h := Ideal.isPrime_int_iff.mp hI.isPrime
  · have h₂ := primeSpan_maximal 2 Nat.prime_two
    have he := hI.eq_of_le h₂.ne_top (bot_le : (⊥ : Ideal ℤ) ≤ Ideal.span {(2 : ℤ)})
    exact False.elim ((Ideal.span_singleton_eq_bot.not.mpr (by norm_num : (2 : ℤ) ≠ 0)) he.symm)
  · exact h

private theorem integer_jacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr ?_
  intro I hI
  obtain rfl | ⟨p, hp, rfl⟩ := Ideal.isPrime_int_iff.mp hI
  · refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_bot]
    by_contra hx0
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmem : x ∈ Ideal.span {(q : ℤ)} :=
      Ideal.mem_sInf.mp hx ⟨bot_le, primeSpan_maximal q hprime⟩
    have hd : q ∣ x.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hmem)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hd
    omega
  · let _ := primeSpan_maximal p hp
    exact Ideal.jacobson_eq_self_of_isMaximal

end MO172341

open MO172341

theorem OMA.solution : type_of% @OMA.S_mo_172341.main := by
  intro h
  let _ : IsJacobsonRing ℤ := integer_jacobson
  apply MO172341.not_finite
  apply h ℤ primeReciprocalSpan
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := maximal_eq_primeSpan m hm
    exact separated_at_prime p hp
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := maximal_eq_primeSpan m hm
    exact fiber_finite p hp
