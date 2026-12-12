import OMAStatements.S_mo_431153
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Rigidity of ordinary exponential modes on closed time scales

Credit: @MMexicann
Source: https://mathoverflow.net/questions/431153

For the local exponential calculation compare J. L. Cieśliński,
https://arxiv.org/abs/1003.0697, proof of Theorem 4.3.
The ratio of the derivative to the function determines the step size by
strict convexity, even when comparing a gap with a dense point. We recover
the entire time scale from the step size, including all endpoint cases.
-/

namespace OMA.P_mo_431153

open Set OMA.S_mo_431153

noncomputable def rate (c h : ℝ) : ℝ :=
  if h = 0 then c else (Real.exp (c * h) - 1) / h

lemma rate_inj {c : ℝ} (hc : c ≠ 0) : Set.InjOn (rate c) (Set.Ici 0) := by
  suffices hm : StrictMonoOn (rate c) (Set.Ici 0) from hm.injOn
  intro x hx y _ hxy
  change 0 ≤ x at hx
  have hy : 0 < y := hx.trans_lt hxy
  by_cases hx0 : x = 0
  · simp only [rate, hx0, hy.ne', ↓reduceIte, lt_div_iff₀ hy]
    exact lt_sub_iff_add_lt.mpr (Real.add_one_lt_exp (mul_ne_zero hc hy.ne'))
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  simp only [rate, hx0, hy.ne', ↓reduceIte, div_lt_div_iff₀ hx' hy]
  have h₁ := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (neg_ne_zero.mpr (mul_ne_zero hc hx0))) (Real.exp_pos (c * x))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
  have h₂ := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (mul_ne_zero hc (sub_pos.mpr hxy).ne')) (Real.exp_pos (c * x))
  rw [← Real.exp_add, show c * x + c * (y - x) = c * y by ring] at h₂
  linarith only [mul_lt_mul_of_pos_left h₁ (sub_pos.mpr hxy), mul_lt_mul_of_pos_left h₂ hx']

lemma jump_ge {T : Set ℝ} (x : ℝ) : x ≤ jump T x := by
  unfold jump
  split
  · next h =>
      obtain ⟨y, hy, hxy⟩ := h
      exact le_csInf ⟨y, hy, hxy⟩ fun z hz => le_of_lt hz.2
  · exact le_rfl

lemma interval_iff {T : Set ℝ} (hT : IsClosed T) :
    T.OrdConnected ↔ ∀ x ∈ T, (∃ y ∈ T, x < y) → jump T x = x := by
  constructor
  · intro h x hx hright
    refine le_antisymm ?_ (jump_ge x)
    simp only [jump, hright, ↓reduceIte]
    obtain ⟨y, hy, hxy⟩ := hright
    by_contra! hgap
    obtain ⟨z, hxz, hz⟩ := exists_between (lt_min hxy hgap)
    obtain ⟨hzy, hzs⟩ := lt_min_iff.mp hz
    have hzT : z ∈ T := h.out hx hy ⟨hxz.le, hzy.le⟩
    exact hzs.not_ge (csInf_le (bddBelow_Ioi.mono inter_subset_right) ⟨hzT, hxz⟩)
  · intro h
    constructor
    intro a ha b hb
    apply IsClosed.Icc_subset_of_forall_exists_gt (hT.inter isClosed_Icc) ha
    intro x hx y hy
    have hright : ∃ t ∈ T, x < t := ⟨b, hb, hx.2.2⟩
    have hj := h x hx.1 hright
    simp only [jump, hright, ↓reduceIte] at hj
    by_contra hn
    have hlow : y ≤ sInf (T ∩ Ioi x) := by
      refine le_csInf ⟨b, hb, hx.2.2⟩ ?_
      intro z hz
      exact le_of_not_ge fun hzy => hn ⟨z, hz.1, hz.2, hzy⟩
    exact (show x < y from hy).not_ge (hj ▸ hlow)

/-- Distinct grid points are at least one mesh width apart. -/
lemma grid_sep {T : Set ℝ} {h : ℝ} (hh : 0 < h) (g : Grid T h)
    {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x < y) : x + h ≤ y := by
  obtain ⟨n, hn, _⟩ := g x hx y hy hxy
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero, zero_mul, add_zero] at hn
    exact hxy.ne hn.symm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  rw [hn]
  exact add_le_add_right (le_mul_of_one_le_left hh.le hn1) _

lemma grid_active {T : Set ℝ} {h : ℝ} (hh : 0 < h) (g : Grid T h)
    {x : ℝ} (hx : x ∈ T) (ha : Active T x) : ∃ y ∈ T, x < y := by
  rcases ha with ha | ha
  · exact ha
  obtain ⟨y, ⟨hnear, hy⟩, hne⟩ := accPt_iff_nhds.mp ha (Ioi (x - h))
    (Ioi_mem_nhds (sub_lt_self x hh))
  rcases hne.lt_or_gt with hlt | hgt
  · exact False.elim ((not_lt_of_ge (grid_sep hh g hy hx hlt)) (sub_lt_iff_lt_add.mp hnear))
  · exact ⟨y, hy, hgt⟩

lemma grid_iff {T : Set ℝ} (hT : IsClosed T) {h : ℝ} (hh : 0 < h) :
    Grid T h ↔ ∀ x ∈ T, (∃ y ∈ T, x < y) → jump T x = x + h := by
  classical
  constructor
  · intro g x hx hex
    simp only [jump, hex, ↓reduceIte]
    apply IsLeast.csInf_eq
    refine ⟨⟨?_, lt_add_of_pos_right x hh⟩, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := hex
      obtain ⟨n, hn, hmem⟩ := g x hx y hy hxy
      have hn0 : n ≠ 0 := by
        intro he
        rw [he, Nat.cast_zero, zero_mul, add_zero] at hn
        exact hxy.ne hn.symm
      simpa only [Nat.cast_one, one_mul] using hmem 1 (Nat.one_le_iff_ne_zero.mpr hn0)
    · exact fun _ hy => grid_sep hh g hx hy.1 hy.2
  · intro hj x hx y hy hxy
    have walk (N : ℕ) (u : ℝ) (hu : u ∈ T) (huy : u ≤ y) (hb : y ≤ u + (N : ℝ) * h) :
        ∃ n : ℕ, y = u + (n : ℝ) * h ∧ ∀ k : ℕ, k ≤ n → u + (k : ℝ) * h ∈ T := by
      induction N generalizing u with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero] at hb
        exact ⟨0, by simpa using hb.antisymm huy, by simpa using hu⟩
      | succ N ih =>
        rcases huy.eq_or_lt with he | hlt
        · exact ⟨0, by simpa using he.symm, by simpa using hu⟩
        have hex : ∃ v ∈ T, u < v := ⟨y, hy, hlt⟩
        have hs := hj u hu hex
        simp only [jump, hex, ↓reduceIte] at hs
        have hbdd : BddBelow (T ∩ Ioi u) := ⟨u, fun _ hv => le_of_lt hv.2⟩
        have hm : u + h ∈ T := by
          rw [← hs]
          exact closure_minimal inter_subset_left hT
            (csInf_mem_closure ⟨y, hy, hlt⟩ hbdd)
        have hle : u + h ≤ y := by
          rw [← hs]
          exact csInf_le hbdd ⟨hy, hlt⟩
        have hb' : y ≤ (u + h) + (N : ℝ) * h := by
          rw [Nat.cast_succ, add_mul, one_mul] at hb
          linarith
        obtain ⟨n, hn, hmem⟩ := ih (u + h) hm hle hb'
        refine ⟨n + 1, ?_, ?_⟩
        · rw [hn, Nat.cast_add, Nat.cast_one]
          ring
        · rintro (_ | k) hk
          · simpa using hu
          · rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * h) h, ← add_assoc]
            exact hmem k (Nat.le_of_succ_le_succ hk)
    obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / h)
    exact walk N x hx hxy.le (by linarith [(div_lt_iff₀ hh).mp hN])

lemma dense_active {T : Set ℝ} {x : ℝ} (ha : Active T x) (hj : jump T x = x) :
    AccPt x (Filter.principal T) := by
  rcases ha with hl | h
  · have hn : (T ∩ Ioi x).Nonempty := by
      obtain ⟨y, hy, hxy⟩ := hl
      exact ⟨y, hy, hxy⟩
    have hb : BddBelow (T ∩ Ioi x) := ⟨x, fun _ hy => le_of_lt hy.2⟩
    simp only [jump, hl, ↓reduceIte] at hj
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    have hm := csInf_mem_closure hn hb
    rw [hj] at hm
    exact closure_mono (show T ∩ Ioi x ⊆ T \ {x} from
      fun _ hy => ⟨hy.1, ne_of_gt hy.2⟩) hm
  · exact h

lemma delta_rate {T : Set ℝ} {x : ℝ} (ha : Active T x) (c v : ℝ) :
    HasDelta T (fun t => Real.exp (c * t)) x v ↔
      v = rate c (jump T x - x) * Real.exp (c * x) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (c * Real.exp (c * x)) x := by
    simpa only [mul_one, mul_comm c (Real.exp (c * x))] using
      ((hasDerivAt_id' x).const_mul c).exp
  by_cases hj : jump T x = x
  · simp only [HasDelta, hj, sub_self, rate, ↓reduceIte]
    have hu := (dense_active ha hj).uniqueDiffWithinAt
    constructor
    · intro h
      exact (h.derivWithin hu).symm.trans (hd.hasDerivWithinAt.derivWithin hu)
    · rintro rfl
      exact hd.hasDerivWithinAt
  · have hne := sub_ne_zero.mpr hj
    have he : Real.exp (c * jump T x) =
        Real.exp (c * (jump T x - x)) * Real.exp (c * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [HasDelta, hj, rate, hne, ↓reduceIte]
    rw [and_iff_right hd.continuousAt.continuousWithinAt, div_mul_eq_mul_div,
      eq_div_iff hne, sub_mul, one_mul, he, eq_comm]

lemma eigen_rates (T : Set ℝ) (c : ℝ) :
    Eigen T c ↔ ∃ r : ℝ, ∀ x ∈ T, Active T x → rate c (jump T x - x) = r := by
  unfold Eigen
  refine exists_congr fun r => forall_congr' fun x => forall_congr' fun _ => ?_
  exact forall_congr' fun ha => by
    rw [delta_rate ha, mul_left_inj' (Real.exp_pos (c * x)).ne', eq_comm]

/-- Recover a common graininess from the eigenvalue at any nonterminal point. -/
lemma classify {T : Set ℝ} (hT : IsClosed T) {c : ℝ} (hc : c ≠ 0) :
    Eigen T c ↔ T.OrdConnected ∨ ∃ h : ℝ, 0 < h ∧ Grid T h := by
  rw [eigen_rates]
  constructor
  · rintro ⟨r, hr⟩
    by_cases hn : ∃ t ∈ T, ∃ y ∈ T, t < y
    · obtain ⟨t, ht, ht'⟩ := hn
      let h := jump T t - t
      have hh : 0 ≤ h := sub_nonneg.mpr (jump_ge _)
      have hs (x : ℝ) (hx : x ∈ T) (hu : ∃ y ∈ T, x < y) : jump T x = x + h := by
        have he : jump T x - x = h := rate_inj hc (sub_nonneg.mpr (jump_ge _)) hh
          ((hr x hx (.inl hu)).trans (hr t ht (.inl ht')).symm)
        linarith
      rcases hh.eq_or_lt with he | hp
      · left
        exact (interval_iff hT).mpr fun x hx hu => by rw [hs x hx hu, ← he, add_zero]
      · exact Or.inr ⟨h, hp, (grid_iff hT hp).mpr hs⟩
    · exact Or.inl ((interval_iff hT).mpr fun x hx hu => (hn ⟨x, hx, hu⟩).elim)
  · rintro (ho | ⟨h, hp, hg⟩)
    · refine ⟨rate c 0, fun x hx _ => ?_⟩
      have hj : jump T x = x := by
        by_cases hu : ∃ y ∈ T, x < y
        · exact (interval_iff hT).mp ho x hx hu
        · simp only [jump, hu, ↓reduceIte]
      rw [hj, sub_self]
    · refine ⟨rate c h, fun x hx ha => ?_⟩
      rw [(grid_iff hT hp).mp hg x hx (grid_active hp hg hx ha), add_sub_cancel_left]

lemma integers_grid : Grid (range ((↑) : ℤ → ℝ)) 1 := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  have h : a < b := by exact_mod_cast hab
  refine ⟨(b - a).toNat, ?_, fun k _ => ⟨a + k, ?_⟩⟩
  · have hn : ((b - a).toNat : ℝ) = (b : ℝ) - a := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h.le)
    rw [hn, mul_one]
    ring
  · simp

/-- The two successive steps are 1 and 2, forcing distinct eigenvalues. -/
lemma irregular {c : ℝ} (hc : c ≠ 0) : ¬ Eigen {0, 1, 3} c := by
  let T : Set ℝ := {0, 1, 3}
  have h0 : (0 : ℝ) ∈ T := by simp [T]
  have h1 : (1 : ℝ) ∈ T := by simp [T]
  have h3 : (3 : ℝ) ∈ T := by simp [T]
  have a : ∃ y ∈ T, 0 < y := ⟨1, h1, zero_lt_one⟩
  have b : ∃ y ∈ T, 1 < y := ⟨3, h3, by norm_num⟩
  have j0 : jump T 0 = 1 := by
    simp only [jump, a, ↓reduceIte]
    apply IsLeast.csInf_eq
    refine ⟨⟨h1, by norm_num⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    simp only [T, mem_insert_iff, mem_singleton_iff] at hz
    change 0 < z at hz'
    rcases hz with rfl | rfl | rfl <;> norm_num at *
  have j1 : jump T 1 = 3 := by
    simp only [jump, b, ↓reduceIte]
    apply IsLeast.csInf_eq
    refine ⟨⟨h3, by norm_num⟩, ?_⟩
    rintro z ⟨hz, hz'⟩
    simp only [T, mem_insert_iff, mem_singleton_iff] at hz
    change 1 < z at hz'
    rcases hz with rfl | rfl | rfl <;> norm_num at *
  intro he
  obtain ⟨r, hr⟩ := (eigen_rates T c).mp he
  have hd : jump T 0 - 0 = jump T 1 - 1 :=
    rate_inj hc (sub_nonneg.mpr (jump_ge _)) (sub_nonneg.mpr (jump_ge _))
      ((hr 0 h0 (.inl a)).trans (hr 1 h1 (.inl b)).symm)
  rw [j0, j1] at hd
  norm_num at hd

end OMA.P_mo_431153

open OMA.P_mo_431153

theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro c hc
  refine ⟨fun T _ hT => classify hT hc, ?_, ?_, irregular hc⟩
  · exact (classify isClosed_univ hc).mpr (Or.inl inferInstance)
  · exact (classify Real.isClosed_range_intCast hc).mpr
      (Or.inr ⟨1, zero_lt_one, integers_grid⟩)
