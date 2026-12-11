import OMAReductions.R_Rule30_centerColumn_frequency_half_R1

-- Credit: @MMexicann

-- Rule 30. A sparse-shift criterion for balance via two one-sided correlation bounds.
-- At two times, group the left neighbours according to whether the two OR gates agree.
-- For each tolerance, the two one-sided bounds are required only for sufficiently
-- separated pairs. The time threshold may depend on the pair. Rule 30 turns the
-- sum of these contributions into the correlation of the next two central cells.
-- For target accuracy 1/k take H = 4*k^2 equally spaced shifts beyond the lag cutoff.
-- Their window energy is at most 2*H*N. The resulting bound for the mean leaves
-- a quarter of the error budget for the omitted endpoints.
open Finset Filter Rule30

namespace OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1

/-- On equal gates the left bits have asymptotically no positive excess of agreements. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ D : ℕ, ∀ i j : ℕ, i + D ≤ j ∨ j + D ≤ i →
    ∀ᶠ N : ℕ in atTop, (q : ℤ) * (∑ t ∈ range N,
      if (state (t + i) 0 || state (t + i) 1) = (state (t + j) 0 || state (t + j) 1)
      then (if state (t + i) (-1) = state (t + j) (-1) then (1 : ℤ) else -1)
      else 0) ≤ (N : ℤ)

/-- On different gates the left bits have asymptotically no positive excess of disagreements. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ D : ℕ, ∀ i j : ℕ, i + D ≤ j ∨ j + D ≤ i →
    ∀ᶠ N : ℕ in atTop, (q : ℤ) * (∑ t ∈ range N,
      if (state (t + i) 0 || state (t + i) 1) = (state (t + j) 0 || state (t + j) 1)
      then 0
      else (if state (t + i) (-1) = state (t + j) (-1) then (-1 : ℤ) else 1)) ≤ (N : ℤ)

lemma gate_product (a b c d : Bool) :
    (if xor a b then (1 : ℤ) else -1) * (if xor c d then (1 : ℤ) else -1) =
    (if b = d then (if a = c then (1 : ℤ) else -1) else 0) +
    (if b = d then 0 else (if a = c then (-1 : ℤ) else 1)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A fixed shift changes a prefix sum of unit signs by at most twice the shift. -/
lemma prefix_shift (x : ℕ → ℤ) (hx : ∀ t, |x t| = 1) (N d : ℕ) :
    |(∑ t ∈ range N, x t) - ∑ t ∈ range N, x (t + d)| ≤ 2 * (d : ℤ) := by
  have hb (u : ℕ) : |∑ t ∈ range d, x (u + t)| ≤ (d : ℤ) := by
    simpa [hx] using abs_sum_le_sum_abs (fun t => x (u + t)) (range d)
  have he : (∑ t ∈ range N, x t) - ∑ t ∈ range N, x (t + d) =
      (∑ t ∈ range d, x (0 + t)) - ∑ t ∈ range d, x (N + t) := by
    have h := sum_range_add x N d
    rw [Nat.add_comm N d, sum_range_add] at h
    simp only [Nat.zero_add, Nat.add_comm _ d]
    linarith
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (hb 0) (hb N)).trans_eq (two_mul _).symm)

/-- Adding the prefix bounds over the shifts bounds the total boundary cost. -/
lemma prefix_edges (x : ℕ → ℤ) (hx : ∀ t, |x t| = 1) (N H B : ℕ)
    (d : ℕ → ℕ) (hd : ∀ i ∈ range H, d i ≤ B) :
    (H : ℤ) * |∑ t ∈ range N, x t| ≤
      |∑ t ∈ range N, ∑ i ∈ range H, x (t + d i)| + (H : ℤ) * (2 * B) := by
  let A := ∑ t ∈ range N, x t
  let Y := ∑ i ∈ range H, ∑ t ∈ range N, x (t + d i)
  have he : |(H : ℤ) * A - Y| ≤ (H : ℤ) * (2 * B) := by
    calc
      _ = |∑ i ∈ range H, (A - ∑ t ∈ range N, x (t + d i))| := by
        simp [sum_sub_distrib, Y]
      _ ≤ ∑ i ∈ range H, |A - ∑ t ∈ range N, x (t + d i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range H, 2 * (B : ℤ) := by
        apply sum_le_sum
        intro i hi
        exact (prefix_shift x hx N (d i)).trans (by gcongr; exact hd i hi)
      _ = _ := by simp
  rw [sum_comm (s := range N) (t := range H)]
  change (H : ℤ) * |A| ≤ |Y| + _
  have hb := abs_add_le Y ((H : ℤ) * A - Y)
  rw [add_sub_cancel, abs_mul, abs_of_nonneg (Int.natCast_nonneg H)] at hb
  exact hb.trans (add_le_add le_rfl he)

/-- An expanded square. Separate the diagonal from the sparse correlations. -/
lemma window_energy (x : ℕ → ℤ) (hx : ∀ t, |x t| = 1) (N H : ℕ) (hH : 0 < H)
    (d : ℕ → ℕ)
    (hc : ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j →
      (H : ℤ) * (∑ t ∈ range N, x (t + d i) * x (t + d j)) ≤ (N : ℤ)) :
    (∑ t ∈ range N, (∑ i ∈ range H, x (t + d i)) ^ 2) ≤ 2 * (H : ℤ) * N := by
  let f := fun t i j : ℕ => x (t + d i) * x (t + d j)
  have hs : ∀ t, x t * x t = 1 := by
    intro t
    rw [← sq, ← sq_abs, hx, one_pow]
  have hrow (i : ℕ) (hi : i ∈ range H) :
      (∑ j ∈ range H, (H : ℤ) * ∑ t ∈ range N, f t i j) ≤ 2 * (H : ℤ) * N := by
    calc
      _ ≤ ∑ j ∈ range H, ((N : ℤ) + if j = i then (H : ℤ) * N else 0) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j = i
        · subst j
          simp [f, hs]
        · rw [ite_eq_right h, add_zero]
          exact hc i hi j hj (Ne.symm h)
      _ = _ := by simp [sum_add_distrib, hi]; ring
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < H by exact_mod_cast hH)
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range H, (H : ℤ) * ∑ t ∈ range N, f t i j := by
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm (s := range N) (t := range H)]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [f, mul_comm]
    _ ≤ ∑ _i ∈ range H, 2 * (H : ℤ) * N := sum_le_sum hrow
    _ = _ := by simp

/-- Completing a square bounds the first moment without divisions or square roots. -/
lemma window_sum (w : ℕ → ℤ) (N H k : ℕ) (hH : H = 4 * k ^ 2) (hp : 0 < H)
    (he : (∑ t ∈ range N, (w t)^2) ≤ 2 * (H : ℤ) * N) :
    4 * (k : ℤ) * |∑ t ∈ range N, w t| ≤ 3 * (H : ℤ) * N := by
  have hH' : (H : ℤ) = 4 * (k : ℤ)^2 := by exact_mod_cast hH
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < H by exact_mod_cast hp)
  calc
    _ ≤ (H : ℤ) * (4 * (k : ℤ) * ∑ t ∈ range N, |w t|) := by
      gcongr; exact abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ range N, (H : ℤ) * (4 * (k : ℤ) * |w t|) := by simp only [mul_sum]
    _ ≤ ∑ t ∈ range N, (2 * (k : ℤ)^2 * (w t)^2 + 2 * (H : ℤ)^2) := by
      apply sum_le_sum
      intro t _
      have h := sq_nonneg ((k : ℤ) * |w t| - H)
      rw [sub_sq, mul_pow, sq_abs] at h
      linarith
    _ = 2 * (k : ℤ)^2 * (∑ t ∈ range N, (w t)^2) + N * (2 * (H : ℤ)^2) := by
      simp [sum_add_distrib, ← mul_sum]
    _ ≤ 2 * (k : ℤ)^2 * (2 * (H : ℤ) * N) + N * (2 * (H : ℤ)^2) := by gcongr
    _ = _ := by rw [hH']; ring

/-- A finite van der Corput estimate for arbitrary shifts bounded by B. -/
lemma sparse_average (x : ℕ → ℤ) (hx : ∀ t, |x t| = 1) (N H k B : ℕ)
    (hH : H = 4 * k ^ 2) (hp : 0 < H) (hN : 8 * k * B ≤ N)
    (d : ℕ → ℕ) (hd : ∀ i ∈ range H, d i ≤ B)
    (hc : ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j →
      (H : ℤ) * (∑ t ∈ range N, x (t + d i) * x (t + d j)) ≤ (N : ℤ)) :
    (k : ℤ) * |∑ t ∈ range N, x t| ≤ (N : ℤ) := by
  have he := window_energy x hx N H hp d hc
  have hs := window_sum (fun t => ∑ i ∈ range H, x (t + d i)) N H k hH hp he
  have ha := prefix_edges x hx N H B d hd
  have hN' : 8 * (k : ℤ) * B ≤ (N : ℤ) := by exact_mod_cast hN
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 4 * H by positivity)
  calc
    _ = 4 * (k : ℤ) * ((H : ℤ) * |∑ t ∈ range N, x t|) := by ring
    _ ≤ 4 * (k : ℤ) * (|∑ t ∈ range N, ∑ i ∈ range H, x (t + d i)| +
        (H : ℤ) * (2 * B)) := by gcongr
    _ = 4 * (k : ℤ) * |∑ t ∈ range N, ∑ i ∈ range H, x (t + d i)| +
        (H : ℤ) * (8 * (k : ℤ) * B) := by ring
    _ ≤ 3 * (H : ℤ) * N + (H : ℤ) * N := add_le_add hs (by gcongr)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Rule30_centerColumn_frequency_half_R1.H2 := by
  intro h₁ h₂ k hk
  let H := 4 * k ^ 2
  have hp : 0 < H := by unfold H; positivity
  obtain ⟨D, hD⟩ := h₁ (2 * H) (by omega)
  obtain ⟨E, hE⟩ := h₂ (2 * H) (by omega)
  let s := max D E
  let d := fun i : ℕ => s * i + 1
  let x := fun t : ℕ => if centerColumn t then (1 : ℤ) else -1
  have hx : ∀ t, |x t| = 1 := by intro t; simp [x]; split <;> simp
  have hc : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j →
      (H : ℤ) * (∑ t ∈ range N, x (t + d i) * x (t + d j)) ≤ (N : ℤ) := by
    apply (eventually_all_finset _).mpr
    intro i _
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h => (h hij).elim)
    have hsep : s * i + s ≤ s * j ∨ s * j + s ≤ s * i := by
      rcases lt_or_gt_of_ne hij with h | h
      · left; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      · right; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    have hd : D ≤ s := le_max_left _ _
    have he : E ≤ s := le_max_right _ _
    filter_upwards [hD (s * i) (s * j) (by omega), hE (s * i) (s * j) (by omega)]
      with N ha hb
    intro _
    let g := fun t => state t 0 || state t 1
    let l := fun t => state t (-1)
    let A := fun u v => if g u = g v then (if l u = l v then (1 : ℤ) else -1) else 0
    let B := fun u v => if g u = g v then 0 else (if l u = l v then (-1 : ℤ) else 1)
    have heq : ∀ t, x (t + d i) * x (t + d j) =
        A (t + s * i) (t + s * j) + B (t + s * i) (t + s * j) := by
      intro t
      unfold d
      rw [← Nat.add_assoc, ← Nat.add_assoc t (s * j) 1]
      exact gate_product (l (t + s * i)) (g (t + s * i)) (l (t + s * j)) (g (t + s * j))
    simp only [heq, sum_add_distrib]
    change (↑(2 * H) : ℤ) * (∑ t ∈ range N, A (t + s * i) (t + s * j)) ≤ (N : ℤ) at ha
    change (↑(2 * H) : ℤ) * (∑ t ∈ range N, B (t + s * i) (t + s * j)) ≤ (N : ℤ) at hb
    push_cast at ha hb
    linarith only [ha, hb]
  apply eventually_atTop.1
  filter_upwards [hc, eventually_ge_atTop (8 * k * (s * H + 1))] with N hn hb
  apply sparse_average x hx N H k (s * H + 1) rfl hp hb d _ hn
  intro i hi
  exact Nat.add_le_add_right (Nat.mul_le_mul_left s (mem_range.mp hi).le) 1

end OMA.R_Rule30_centerColumn_frequency_half_R1_H2_R1
