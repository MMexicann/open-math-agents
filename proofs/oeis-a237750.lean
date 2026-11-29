import OMAStatements.S_oeis_a237750

-- Problem: A237750: Number of partitions of n having depth 2; see Comments.
-- Upstream: formal-conjectures statements/oeis-a237750.lean:0 (declaration OMA.S_oeis_a237750.main)
-- The original proof is by @agchua, PR #30662.
-- Proof idea. A repeated part of f(t) comes from two distinct parts of t. Their
-- multiplicities cannot both be one, so one of those parts has at least doubled.
-- By induction every repeated part of c(j,P) is at least 2^j. If P has depth d >= 1, c(d-1,P)
-- has a repeated part y >= 2^(d-1), so n = sum of c(d-1,P) >= 2y >= 2^d. Witness: with
-- U(0) = {} and U(k+1) = {2} + 2*U(k) (that is {2, 4, ..., 2^k}), the partition {1, 1} + U(k) of
-- 2^(k+1) has f-image {2} + U(k), which is 2*({1, 1} + U(k-1)) for k >= 1; f commutes with
-- scaling, so the depth of c*({1, 1} + U(k)) is k+1 for every c > 0.

open OMA.S_oeis_a237750 in
theorem OMA.solution : type_of% @OMA.S_oeis_a237750.main := by
  -- If both preimages of a repeated part were singletons, they would coincide.
  have Fstep : ∀ (t : Multiset ℕ) (y : ℕ), 2 ≤ (f t).count y →
      ∃ x, 2 ≤ t.count x ∧ t.count x * x = y := by
    intro t y hy
    have hcount : (f t).count y = (t.toFinset.filter (fun x => y = t.count x * x)).card :=
      Multiset.count_map _ _ _
    rw [hcount] at hy
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hy
    rw [Finset.mem_filter, Multiset.mem_toFinset] at ha hb
    by_cases hc : 2 ≤ t.count a
    · exact ⟨a, hc, ha.2.symm⟩
    · refine ⟨b, ?_, hb.2.symm⟩
      by_contra hb'
      have ha0 := Multiset.count_pos.mpr ha.1
      have hb0 := Multiset.count_pos.mpr hb.1
      obtain ⟨hca, hcb⟩ : t.count a = 1 ∧ t.count b = 1 := by omega
      exact hab (by simpa only [hca, hcb, one_mul] using ha.2.symm.trans hb.2)
  -- every repeated part of c(j,s) is at least 2^j
  have Key : ∀ (s : Multiset ℕ), (∀ x ∈ s, 0 < x) →
      ∀ j y, 2 ≤ (f^[j] s).count y → 2 ^ j ≤ y := by
    intro s hs j
    induction j with
    | zero =>
      intro y hy
      rw [pow_zero]
      exact Nat.succ_le_of_lt (hs y (Multiset.count_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hy)))
    | succ j ih =>
      intro y hy
      rw [Function.iterate_succ_apply'] at hy
      obtain ⟨x, hx2, hxy⟩ := Fstep _ y hy
      have hx := ih x hx2
      have h1 : 2 * x ≤ (f^[j] s).count x * x := Nat.mul_le_mul_right x hx2
      rw [pow_succ]
      omega
  -- f keeps the sum
  have Fsum : ∀ t : Multiset ℕ, (f t).sum = t.sum := by
    intro t
    unfold f
    rw [← Finset.sum_eq_multiset_sum, Finset.sum_multiset_count t]
    simp only [smul_eq_mul]
  have Isum : ∀ (t : Multiset ℕ) (j : ℕ), (f^[j] t).sum = t.sum := by
    intro t j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Fsum, ih]
  -- the lower bound
  have Lower : ∀ d n : ℕ, 1 ≤ n → n < 2 ^ d → ∀ P : Nat.Partition n, ¬ HasDepth P.parts d := by
    intro d n hn hlt P hP
    cases d with
    | zero =>
      rw [pow_zero] at hlt
      omega
    | succ e =>
      obtain ⟨-, hP2⟩ := hP
      have hnd : ¬ (f^[e] P.parts).Nodup := hP2 e (by omega)
      rw [Multiset.nodup_iff_count_le_one] at hnd
      simp only [not_forall, not_le] at hnd
      obtain ⟨y, hy⟩ := hnd
      have hy2 : 2 ≤ (f^[e] P.parts).count y := by omega
      have hky := Key P.parts (fun x hx => P.parts_pos hx) e y hy2
      have hrep : Multiset.replicate 2 y ≤ f^[e] P.parts := Multiset.le_count_iff_replicate_le.mp hy2
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp hrep
      have hs : (f^[e] P.parts).sum = n := by rw [Isum, P.parts_sum]
      rw [hu, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hs
      rw [pow_succ] at hlt
      omega
  -- the witnesses
  let U (k : ℕ) : Multiset ℕ := (Multiset.range k).map (fun i => 2 ^ (i + 1))
  have hU0 : U 0 = 0 := by simp [U]
  have hUs (k : ℕ) : U (k + 1) = 2 ::ₘ (U k).map (fun x => 2 * x) := by
    rw [Nat.add_comm k 1]
    simp only [U, Multiset.range_add, Multiset.range_succ 0, Multiset.range_zero,
      Multiset.map_cons, Multiset.cons_add,
      zero_add, Multiset.map_map, pow_one]
    congr 1
    apply Multiset.map_congr rfl
    intro i _
    simp only [Function.comp_apply, Nat.add_comm 1 i, pow_succ']
  have Uge (k x : ℕ) (hx : x ∈ U k) : 2 ≤ x := by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i + 1 by omega)
  have Unodup (k : ℕ) : (U k).Nodup :=
    (Multiset.nodup_map_iff_of_injective
      ((Nat.pow_right_injective (by decide : 2 ≤ 2)).comp Nat.succ_injective)).2
      (Multiset.nodup_range k)
  have Usum (k : ℕ) : (U k).sum + 2 = 2 ^ (k + 1) := by
    induction k with
    | zero => norm_num [hU0]
    | succ k ih =>
      rw [hUs k, Multiset.sum_cons, pow_succ]
      have h := Multiset.sum_map_mul_left (s := U k) (f := id) (a := 2)
      simp only [id_eq, Multiset.map_id'] at h
      omega
  -- f on {1, 1} + V
  have F2 : ∀ V : Multiset ℕ, V.Nodup → (∀ x ∈ V, 2 ≤ x) → f (1 ::ₘ 1 ::ₘ V) = 2 ::ₘ V := by
    intro V hVn hV
    have h1V : (1 : ℕ) ∉ V := fun h => absurd (hV 1 h) (by norm_num)
    have h1V' : (1 : ℕ) ∉ V.toFinset := by
      rw [Multiset.mem_toFinset]
      exact h1V
    have hc1 : (1 ::ₘ 1 ::ₘ V).count 1 = 2 := by
      have h0 := Multiset.count_eq_zero.mpr h1V
      rw [Multiset.count_cons_self, Multiset.count_cons_self]
      omega
    have hcx : ∀ x ∈ V, (1 ::ₘ 1 ::ₘ V).count x = 1 := by
      intro x hx
      have hx1 : x ≠ 1 := fun h => by
        have := hV x hx
        omega
      rw [Multiset.count_cons_of_ne hx1, Multiset.count_cons_of_ne hx1,
        Multiset.count_eq_one_of_mem hVn hx]
    unfold f
    rw [Multiset.toFinset_cons, Multiset.toFinset_cons,
      Finset.insert_eq_of_mem (Finset.mem_insert_self (1 : ℕ) _), Finset.insert_val_of_notMem h1V',
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hVn, Multiset.map_cons, hc1, mul_one]
    congr 1
    conv_rhs => rw [← Multiset.map_id' V]
    apply Multiset.map_congr rfl
    intro x hx
    show (1 ::ₘ 1 ::ₘ V).count x * x = x
    rw [hcx x hx, one_mul]
  -- f commutes with scaling
  have F3 : ∀ (c : ℕ) (s : Multiset ℕ), 0 < c →
      f (s.map (fun x => c * x)) = (f s).map (fun x => c * x) := by
    intro c s hc
    have hinj : Function.Injective (fun x : ℕ => c * x) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hc h
    have hinjOn : Set.InjOn (fun x : ℕ => c * x) (s.toFinset : Set ℕ) :=
      fun a _ b _ h => hinj h
    unfold f
    rw [Multiset.toFinset_map, Finset.image_val_of_injOn hinjOn,
      Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro x _
    show (s.map (fun x => c * x)).count (c * x) * (c * x) = c * (s.count x * x)
    rw [Multiset.count_map_eq_count' _ _ hinj x]
    ring
  -- one step of depth
  have Dstep : ∀ (s : Multiset ℕ) (d : ℕ), ¬ s.Nodup → HasDepth (f s) d → HasDepth s (d + 1) := by
    intro s d hs hd
    obtain ⟨h1, h2⟩ := hd
    unfold HasDepth
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply]
      exact h1
    · intro j hj
      cases j with
      | zero => exact hs
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact h2 i (by omega)
  have Ddepth : ∀ k (c : ℕ), 0 < c →
      HasDepth ((1 ::ₘ 1 ::ₘ U k).map (fun x => c * x)) (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro c hc
      apply Dstep _ _ (by simp [Multiset.nodup_cons])
      rw [F3 c _ hc, F2 (U 0) (Unodup 0) (Uge 0), hU0]
      simp [HasDepth]
    | succ k ih =>
      intro c hc
      apply Dstep _ _ (by simp [Multiset.nodup_cons])
      rw [F3 c _ hc, F2 (U (k + 1)) (Unodup (k + 1)) (Uge (k + 1))]
      simpa only [hUs, Multiset.map_cons, Multiset.map_map, Function.comp_apply,
        mul_assoc, mul_one] using ih (c * 2) (by omega)
  have Exist : ∀ d : ℕ, ∃ P : Nat.Partition (2 ^ d), HasDepth P.parts d := by
    intro d
    cases d with
    | zero =>
      have hpos0 : ∀ {i : ℕ}, i ∈ ({1} : Multiset ℕ) → 0 < i := by
        intro i hi
        rw [Multiset.mem_singleton] at hi
        omega
      have hsum0 : ({1} : Multiset ℕ).sum = 2 ^ 0 := by simp
      refine ⟨⟨{1}, hpos0, hsum0⟩, ?_⟩
      simp [HasDepth]
    | succ k =>
      have hpos : ∀ {i : ℕ}, i ∈ 1 ::ₘ 1 ::ₘ U k → 0 < i := by
        intro i hi
        rw [Multiset.mem_cons, Multiset.mem_cons] at hi
        rcases hi with h | h | h
        · omega
        · omega
        · have := Uge k i h
          omega
      have hsum : (1 ::ₘ 1 ::ₘ U k).sum = 2 ^ (k + 1) := by
        rw [Multiset.sum_cons, Multiset.sum_cons]
        have := Usum k
        omega
      refine ⟨⟨1 ::ₘ 1 ::ₘ U k, hpos, hsum⟩, ?_⟩
      have h := Ddepth k 1 (by norm_num)
      have e1 : (1 ::ₘ 1 ::ₘ U k).map (fun x => 1 * x) = 1 ::ₘ 1 ::ₘ U k := by simp
      rw [e1] at h
      exact h
  intro d
  exact ⟨Exist d, Lower d⟩
