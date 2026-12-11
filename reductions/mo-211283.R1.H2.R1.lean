import OMAReductions.R_mo_211283_R1

/-!
A moment criterion for decimal digit-sum drops, by @MMexicann.
The two estimates below are conjectural. Neither specifies the sign of any
individual increment. The first asks for fluctuations on some late blocks.
The second only needs an upper bound on the signed third moment, so large
negative jumps are harmless. The first moment is controlled unconditionally.
-/

namespace OMA.R_mo_211283_R1_H2_R1

open Finset

/-- On arbitrarily late blocks, the sum of squares is at least N²/c. -/
def H1 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a^12) →
    (b%10 = 1 ∨ b%10 = 5 ∨ b%10 = 6) → b%9 = 0 →
    let S := fun k : ℕ => ((Nat.digits 10 (b^k)).sum : ℤ)
    ∃ c : ℤ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
      (n : ℤ)^2 ≤ c * ∑ i ∈ range n, (S (n+i+1) - S (n+i))^2

/-- The positive part of the signed cubic sum is o(N³). -/
def H2 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a^12) →
    (b%10 = 1 ∨ b%10 = 5 ∨ b%10 = 6) → b%9 = 0 →
    let S := fun k : ℕ => ((Nat.digits 10 (b^k)).sum : ℤ)
    ∀ t : ℤ, 0 < t → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      t * (∑ i ∈ range n, (S (n+i+1) - S (n+i))^3) ≤ (n : ℤ)^3

private lemma digitCap (b n : ℕ) (hn : 0 < n) :
    (Nat.digits 10 (b^(n+n))).sum ≤ 18 * b * n := by
  have cap (l : List ℕ) (h : ∀ x ∈ l, x < 10) : l.sum ≤ 9 * l.length := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := h x (by simp)
      have hl := ih fun y hy => h y (by simp [hy])
      rw [List.sum_cons, List.length_cons]
      omega
  have hpow : b < 10^b := Nat.lt_pow_self (by decide : 1 < 10)
  have hlen : (Nat.digits 10 (b^(n+n))).length ≤ b * (n+n) := by
    rw [Nat.digits_length_le_iff (by decide : 1 < 10), pow_mul]
    exact Nat.pow_lt_pow_left hpow (by omega)
  calc
    _ ≤ _ := cap _ fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h
    _ ≤ 9 * (b * (n+n)) := Nat.mul_le_mul_left 9 hlen
    _ = _ := by ring

/-- Nonnegative increments satisfy this interpolation inequality for every K. -/
private lemma interpolate (d : ℕ → ℤ) (n : ℕ) (K : ℤ) (hd : ∀ i, 0 ≤ d i) :
    2*K*n * (∑ i ∈ range n, d i ^ 2) ≤
      (n : ℤ)^2 * (∑ i ∈ range n, d i) + K^2 * (∑ i ∈ range n, d i ^ 3) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  linarith only [mul_nonneg (hd i) (sq_nonneg ((n : ℤ) - K*d i))]

theorem main : H1 → H2 → OMA.R_mo_211283_R1.H2 := by
  intro h₂ h₃ b ha hlast hmod
  let S := fun k : ℕ => ((Nat.digits 10 (b^k)).sum : ℤ)
  obtain ⟨c, hc, hsq⟩ := h₂ b ha hlast hmod
  let L : ℤ := 18 * b + 2
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨m, hcu⟩ := h₃ b ha hlast hmod ((c*L)^2) (by positivity)
  intro hfin
  obtain ⟨r, hr⟩ := hfin.bddAbove
  obtain ⟨n, hn, hs⟩ := hsq (m + r + 1)
  have hn' : 0 < n := by omega
  have hnz : 0 < (n : ℤ) := by omega
  let d := fun i : ℕ => S (n+i+1) - S (n+i)
  have hd (i : ℕ) : 0 ≤ d i := by
    have h : ¬ (Nat.digits 10 (b^(n+i+1))).sum < (Nat.digits 10 (b^(n+i))).sum := by
      intro h
      have := hr (show n+i ∈ {k : ℕ | (Nat.digits 10 (b^(k+1))).sum <
        (Nat.digits 10 (b^k)).sum} from h)
      omega
    unfold d S
    omega
  have hfirst : ∑ i ∈ range n, d i ≤ L * n := by
    have he : ∑ i ∈ range n, d i = S (n+n) - S n := by
      simpa only [d, Nat.add_assoc, Nat.add_zero] using
        (Finset.sum_range_sub (fun i => S (n+i)) n)
    have hcap : S (n+n) ≤ 18 * (b : ℤ) * n := by
      unfold S
      exact_mod_cast digitCap b n hn'
    have hsn : 0 ≤ S n := by unfold S; positivity
    rw [he]
    unfold L
    linarith
  change (n : ℤ)^2 ≤ c * ∑ i ∈ range n, d i ^ 2 at hs
  have ht : (c*L)^2 * (∑ i ∈ range n, d i ^ 3) ≤ (n : ℤ)^3 := hcu n (by omega)
  have hlow := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*L*n)
  have hupp := mul_le_mul_of_nonneg_left hfirst (sq_nonneg (n : ℤ))
  have gap : 1 < L := by unfold L; omega
  linarith only [interpolate d n (c*L) hd, hlow, hupp, ht,
    mul_pos (sub_pos.mpr gap) (pow_pos hnz 3)]

end OMA.R_mo_211283_R1_H2_R1
