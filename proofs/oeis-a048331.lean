import OMAStatements.S_oeis_a048331

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a048331.lean#L42-L42 (via LTS Wiki)
open List Nat OMA.S_oeis_a048331

namespace Repdigits6

-- R k is the base-6 repunit of length k. Each nonzero block runs through the digits 1 to 5.
def R : ℕ → ℕ
  | 0 => 0
  | k + 1 => 6 * R k + 1

def f : ℕ → ℕ
  | 0 => 0
  | i + 1 => (i % 5 + 1) * R (i / 5 + 1)

lemma value (k d : ℕ) : ofDigits 6 (replicate k d) = d * R k := by
  induction k <;> simp [R, replicate_succ, ofDigits_cons, *]
  ring

lemma good : ∀ i, Rep (f i) := by
  rintro (_|i)
  · simp [Rep, f]
  unfold Rep
  rw [f, ← value, digits_ofDigits 6 (by decide)]
  · simp only [mem_replicate]; grind
  · intro x hx; have := mem_replicate.mp hx; omega
  · intro h; have := mem_replicate.mp (getLast_mem h); omega

lemma cover (m : ℕ) (hm : Rep m) : m ∈ Set.range f := by
  by_cases h : m = 0
  · exact ⟨0, h.symm⟩
  have hl : digits 6 m ≠ [] := digits_ne_nil_iff_ne_zero.mpr h
  let k := (digits 6 m).length
  let d := (digits 6 m).getLast hl
  have hd : d ∈ digits 6 m := getLast_mem hl
  have hd0 : d ≠ 0 := getLast_digit_ne_zero 6 h
  have hdB := digits_lt_base (by decide : 1 < 6) hd
  have hk : 0 < k := length_pos_iff.mpr hl
  have w : digits 6 m = replicate k d :=
    eq_replicate_iff.mpr ⟨rfl, fun x hx => hm x hx d hd⟩
  let i := 5 * (k - 1) + (d - 1)
  refine ⟨i + 1, ?_⟩
  rw [f, show i % 5 + 1 = d by omega, show i / 5 + 1 = k by omega, ← value, ← w, ofDigits_digits]

lemma index (n : ℕ) : a n = f n := by
  have t : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    rintro (_|i)
    · decide
    simp only [f]
    by_cases h : i % 5 = 4
    · rw [h, show (i+1) % 5 = 0 by omega, show (i+1) / 5 = i / 5 + 1 by omega]
      simp only [R]; omega
    · rw [show (i+1) % 5 = i % 5 + 1 by omega, show (i+1) / 5 = i / 5 by omega]
      simp only [R, succ_mul]; omega
  have hi : (Set.ofPred Rep).Infinite := (Set.infinite_range_of_injective t.injective).mono
    (by rintro _ ⟨i,rfl⟩; exact good i)
  have z := nth_comp_of_strictMono (p := Rep) (n := n) t cover (fun h => (hi h).elim)
  rw [nth_of_forall (fun i _ => good i)] at z
  exact z.symm

end Repdigits6

open Repdigits6 PowerSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a048331.lean#L151-L179 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_oeis_a048331.main := by
  have recu (n : ℕ) (hn : 10 ≤ n) : (a n : ℤ) = 7 * a (n - 5) - 6 * a (n - 10) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    change (a (m + 10) : ℤ) = 7 * a (m + 5) - 6 * a m
    simp only [Repdigits6.index]
    cases m with
    | zero => decide
    | succ i =>
      change (f (i + 10 + 1) : ℤ) = 7 * f (i + 5 + 1) - 6 * f (i + 1)
      simp only [f, show (i + 10) % 5 = i % 5 by omega, Nat.add_mod_right,
        show (i + 10) / 5 = i / 5 + 1 + 1 by omega, Nat.add_div_right _ (by decide : 0 < 5), R]
      push_cast
      ring
  refine ⟨?_, recu⟩
  have hN : (X * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) : ℚ⟦X⟧) =
      C 1 * X ^ 1 + C 2 * X ^ 2 + C 3 * X ^ 3 + C 4 * X ^ 4 + C 5 * X ^ 5 := by
    simp only [map_ofNat, map_one]
    ring
  have e : ∀ A : ℚ⟦X⟧, A * ((X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (6 * X ^ 5 - 1)) =
      A - C 7 * (A * X ^ 5) + C 6 * (A * X ^ 10) := by
    intro A
    simp only [map_ofNat]
    ring
  rw [hN, e]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> norm_num [Repdigits6.index, f, R]
  · have hr : (a n : ℚ) = 7 * a (n - 5) - 6 * a (n - 10) := by exact_mod_cast recu n hn
    simp (disch := omega) [hn, ite_eq_right, ite_eq_left]
    linarith
