import OMAReductions.R_oeis_a136967_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Credit: @MMexicann

open OMA.S_oeis_a136967

namespace A136967Tail

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.H2.R1.lean#L18-L21 (via LTS Wiki)
lemma unit_digit {n : ℕ} (pos : 0 < n) (good : UsesDigits n) : 1 ≤ n%10 ∧ n%10 ≤ 4 := by
  have last := good (n%10) (by rw [Nat.digits_def' (by decide : 1 < 10) pos]; exact List.mem_cons_self)
  simp only [Finset.mem_insert, Finset.mem_singleton] at last
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.H2.R1.lean#L45-L52 (via LTS Wiki)
lemma peel (coef linear carry quotient digit : ℕ) :
    (coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry)/10 =
      10*coef*quotient^2 + (2*coef*digit+linear)*quotient + (coef*digit^2+linear*digit+carry)/10 ∧
    (coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry)%10 =
      (coef*digit^2+linear*digit+carry)%10 := by
  rw [show coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry =
    (coef*digit^2+linear*digit+carry) + 10*(10*coef*quotient^2+(2*coef*digit+linear)*quotient) by ring]
  simp [Nat.add_mul_div_left, Nat.add_comm]

-- Adapt the finite polynomial carry search to this suffix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.H2.R1.lean#L77-L157 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma min_size (t : ℕ) (root : UsesDigits t)
    (square : UsesDigits (100000*t^2+82222*t+16901)) : 10^11 ≤ t := by
  let check : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ prev n => n == 0 || (decide (1 ≤ n%10 ∧ n%10 ≤ 4) && prev (n/10)))
  have accepts : ∀ depth n : ℕ, UsesDigits n → check depth n = true := by
    intro depth
    induction depth with
    | zero => intro n good; rfl
    | succ depth ih =>
      intro n good
      change (n == 0 || (decide (1 ≤ n%10 ∧ n%10 ≤ 4) && check depth (n/10))) = true
      by_cases zero : n=0
      · simp [zero]
      · simp [unit_digit (Nat.pos_of_ne_zero zero) good, ih _ (OMA.R_oeis_a136967_R1.strip_one good).2]
  let scan : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ carry => check 40 carry) (fun _ prev coef linear carry => check 40 carry ||
      ([1,2,3,4] : List ℕ).any (fun digit => let value := coef*digit^2+linear*digit+carry
        decide (1 ≤ value%10 ∧ value%10 ≤ 4) && prev (10*coef) (2*coef*digit+linear) (value/10)))
  have complete : ∀ fuel coef linear carry t : ℕ, 0 < coef → t < 10^fuel → UsesDigits t →
      UsesDigits (coef*t^2+linear*t+carry) → scan fuel coef linear carry = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro coef linear carry t _ ht _ sq
      have zero : t=0 := by simpa using ht
      subst t
      exact accepts 40 _ (by simpa using sq)
    | succ fuel ih =>
      intro coef linear carry t cpos ht root sq
      change (check 40 carry || ([1,2,3,4] : List ℕ).any (fun digit =>
        let value := coef*digit^2+linear*digit+carry
        decide (1 ≤ value%10 ∧ value%10 ≤ 4) && scan fuel (10*coef) (2*coef*digit+linear) (value/10))) = true
      rw [Bool.or_eq_true]
      by_cases zero : t=0
      · left; subst t; exact accepts 40 _ (by simpa using sq)
      · right
        let digit := t%10
        let quotient := t/10
        have tpos := Nat.pos_of_ne_zero zero
        obtain ⟨dlo,dhi⟩ : 1 ≤ digit ∧ digit ≤ 4 := unit_digit tpos root
        apply List.any_eq_true.mpr
        refine ⟨digit, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
        rw [Bool.and_eq_true]
        have ident : 10*quotient+digit = t := Nat.div_add_mod t 10
        have parts := peel coef linear carry quotient digit
        rw [ident] at parts
        constructor
        · apply decide_eq_true
          rw [← parts.2]
          exact unit_digit (by positivity) sq
        · apply ih _ _ _ quotient (by positivity)
          · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using ht)
          · exact (OMA.R_oeis_a136967_R1.strip_one root).2
          · rw [← parts.1]; exact (OMA.R_oeis_a136967_R1.strip_one sq).2
  have table : scan 11 100000 82222 16901 = false := by decide +kernel
  by_contra! h
  have found := complete 11 100000 82222 16901 t (by decide) h root square
  rw [table] at found
  contradiction

-- One transition in the low-digit automaton.
lemma step {a b c t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (root : UsesDigits t) (square : UsesDigits (a*t^2+b*t+c)) :
    1 ≤ t%10 ∧ t%10 ≤ 4 ∧ 1 ≤ (a*(t%10)^2+b*(t%10)+c)%10 ∧
    (a*(t%10)^2+b*(t%10)+c)%10 ≤ 4 ∧ UsesDigits (t/10) ∧
    UsesDigits (10*a*(t/10)^2 + (2*a*(t%10)+b)*(t/10) +
      (a*(t%10)^2+b*(t%10)+c)/10) := by
  have parts := peel a b c (t/10) (t%10)
  rw [Nat.div_add_mod] at parts
  obtain ⟨hl,hh⟩ := unit_digit ht root
  have hv := unit_digit (by positivity) square
  rw [parts.2] at hv
  refine ⟨hl, hh, hv.1, hv.2, (OMA.R_oeis_a136967_R1.strip_one root).2, ?_⟩
  rw [← parts.1]
  exact (OMA.R_oeis_a136967_R1.strip_one square).2

end A136967Tail

open A136967Tail

theorem OMA.solution : OMA.R_oeis_a136967_R1_H1_R1_H1_R1.H2 := by
  intro t root square
  have ht := min_size t root square
  refine ⟨ht, ?_⟩
  obtain ⟨ha,hb,hc,hd,hq,hs⟩ := step (by decide) (by omega) root square
  have h0 : t % 10 = 1 := by
    rcases (show t%10 = 1 ∨ t%10 = 2 ∨ t%10 = 3 ∨ t%10 = 4 by omega) with z|z|z|z <;>
      rw [z] at hc hd <;> first | exact z | omega
  rw [h0] at hs
  change UsesDigits (1000000*(t/10)^2+282222*(t/10)+19912) at hs
  obtain ⟨ha,hb,hc,hd,hq,hs⟩ := step (by decide) (by omega) hq hs
  have h1 : t / 10 % 10 = 1 := by
    rcases (show t/10%10 = 1 ∨ t/10%10 = 2 ∨ t/10%10 = 3 ∨ t/10%10 = 4 by omega) with z|z|z|z <;>
      rw [z] at hc hd <;> first | exact z | omega
  rw [h1] at hs
  change UsesDigits (10000000*(t/10/10)^2+2282222*(t/10/10)+130213) at hs
  obtain ⟨ha,hb,hc,hd,_,_⟩ := step (by decide) (by omega) hq hs
  have h2 : t / 10 / 10 % 10 = 4 := by
    rcases (show t/10/10%10 = 1 ∨ t/10/10%10 = 2 ∨ t/10/10%10 = 3 ∨ t/10/10%10 = 4 by omega) with z|z|z|z <;>
      rw [z] at hc hd <;> first | exact z | omega
  omega
