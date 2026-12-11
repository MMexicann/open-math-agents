import OMAReductions.R_oeis_a136967_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Basic

-- Step oeis-a136967.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a136967.R1.H1.R1.H1.R1
-- Credit: @MMexicann

open OMA.S_oeis_a136967

namespace DecimalHead

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.lean#L181-L192 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.H2.R1.lean#L23-L28 (via LTS Wiki)
private lemma digit {x : ℕ} (hx : UsesDigits x) (e : ℕ) :
    (x / 10^e = 0 ∨ 1 ≤ x / 10^e % 10) ∧ x / 10^e % 10 ≤ 4 := by
  have hr : UsesDigits (x / 10^e) := by
    induction e with
    | zero => simpa using hx
    | succ e ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases h : x / 10^e = 0
      · simpa [h] using ih
      intro d hd
      apply ih
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]
      exact List.mem_cons_of_mem _ hd
  by_cases h : x / 10^e = 0
  · simp [h]
  have hm := hr _ (by
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]
    exact List.mem_cons_self)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  omega

-- The first omitted digit is at most four, so the discarded part is less than half a unit.
private lemma half {x : ℕ} (hx : UsesDigits x) (e : ℕ) :
    2*x < (2*(x/10^e)+1)*10^e := by
  cases e with
  | zero => simp
  | succ e =>
    have hd := (digit hx e).2
    have hb : x/10^e < (x/10^(e+1))*10+5 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      omega
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10 : ℕ)^e)).mp hb
    calc
      _ < 2 * ((x/10^(e+1)*10+5)*10^e) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = _ := by rw [pow_succ]; ring

-- If the root and its square are written with N and 2N places respectively, take
-- equally many initial places from both. The square may have a leading zero.
private lemma compatible {x : ℕ} (hx : UsesDigits x) (hy : UsesDigits (x^2)) (n e : ℕ) :
    let a := x / 10^e
    let b := x^2 / 10^(n+2*e)
    2*a^2 < (2*b+1)*10^n ∧ 4*b*10^n < (2*a+1)^2 := by
  let a := x / 10^e
  let b := x^2 / 10^(n+2*e)
  have he : 10^(n+2*e) = (10 : ℕ)^n * (10^e)^2 := by
    rw [pow_add, mul_comm 2 e, pow_mul]
  have hp : 0 < ((10 : ℕ)^e)^2 := by positivity
  have ha : a*10^e ≤ x := Nat.div_mul_le_self _ _
  have hb : b*10^(n+2*e) ≤ x^2 := Nat.div_mul_le_self _ _
  have hb' : 2*x^2 < (2*b+1)*10^(n+2*e) := half hy _
  rw [he] at hb hb'
  constructor
  · apply (Nat.mul_lt_mul_right hp).mp
    calc
      2*a^2*(10^e)^2 = 2*(a*10^e)^2 := by ring
      _ ≤ 2*x^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
      _ < _ := by rw [mul_assoc]; exact hb'
  · apply (Nat.mul_lt_mul_right hp).mp
    calc
      4*b*10^n*(10^e)^2 = 4*(b*(10^n*(10^e)^2)) := by ring
      _ ≤ 4*x^2 := Nat.mul_le_mul_left _ hb
      _ = (2*x)^2 := by ring
      _ < ((2*a+1)*10^e)^2 := Nat.pow_lt_pow_left (half hx e) (by decide)
      _ = _ := by rw [mul_pow]

private def children (a : ℕ) : List ℕ :=
  if a = 0 then [0,1,2,3,4] else [10*a+1,10*a+2,10*a+3,10*a+4]

private lemma child {x : ℕ} (hx : UsesDigits x) (e : ℕ) :
    x / 10^e ∈ children (x / 10^(e+1)) := by
  have hd := digit hx e
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  unfold children
  split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

private def rows : ℕ → List (ℕ × ℕ)
  | 0 => [(0,0)]
  | n+1 => (rows n).flatMap fun p =>
      (children p.1).flatMap fun a =>
        ((children p.2).map fun b => (a,b)).filter fun z =>
          decide (0 < z.1 ∧ 2*z.1^2 < (2*z.2+1)*10^(n+1) ∧ 4*z.2*10^(n+1) < (2*z.1+1)^2)

private lemma mem_rows {x : ℕ} (hx : UsesDigits x) (hy : UsesDigits (x^2)) (n e : ℕ)
    (lo : 10^(n+e) ≤ 10*x) (hi : x < 10^(n+e)) :
    (x / 10^e, x^2 / 10^(n+2*e)) ∈ rows n := by
  induction n generalizing e with
  | zero =>
    rw [zero_add] at lo hi ⊢
    have h : x^2 < 10^(2*e) := by
      rw [mul_comm 2 e, pow_mul]
      exact Nat.pow_lt_pow_left hi (by decide)
    simp [rows, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt h]
  | succ n ih =>
    have ha : 0 < x / 10^e := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ))
        (show e+1 ≤ n+1+e by omega)
      rw [pow_succ] at h
      exact Nat.div_pos (by omega) (by positivity)
    have hc := child hy (n+1+2*e)
    rw [show n+1+2*e+1 = n+2*(e+1) by omega] at hc
    rw [show n+1+e = n+(e+1) by omega] at lo hi
    rw [rows]
    refine List.mem_flatMap.mpr ⟨_, ih (e+1) lo hi, ?_⟩
    refine List.mem_flatMap.mpr ⟨_, child hx e, ?_⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hc, rfl⟩,
      decide_eq_true ⟨ha, compatible hx hy (n+1) e⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma six : rows 6 = [(111411,12412),(111414,12413),(333333,111111)] := by
  decide

-- In the all-threes branch the two compatible prefixes must keep extending
-- by 3 and 1. The next interval cannot jump across the forbidden digits.
private lemma forced {s a b : ℕ} (hs : 10 ≤ s)
    (ha : 3*(a/10)+1 = s) (hb : 9*(b/10)+1 = s)
    (da : a%10 ≤ 4) (db : b=0 ∨ 1 ≤ b%10)
    (hl : 2*a^2 < (2*b+1)*(s*10)) (hu : 4*b*(s*10) < (2*a+1)^2) :
    3*a+1 = s*10 ∧ 9*b+1 = s*10 := by
  have hB : 9*b+1 = s*10 := by
    by_contra ne
    have lo : s*10+8 ≤ 9*b := by omega
    have hi : 3*(2*a+1) ≤ 20*s+7 := by omega
    have h1 := Nat.pow_le_pow_left hi 2
    have h2 := Nat.mul_le_mul_right (40*s) lo
    nlinarith only [h1,h2,hu,hs]
  have he := congrArg (fun w : ℕ => w*s) hB
  have hA : 3*a+1 ≤ s*10 := by
    by_contra h
    have lo : 10*s+2 ≤ 3*a := by omega
    have h1 := Nat.pow_le_pow_left lo 2
    nlinarith only [h1,he,hl]
  refine ⟨le_antisymm hA ?_, hB⟩
  by_contra h
  have hi : 3*(2*a+1)+5 ≤ 20*s := by omega
  have lo : 10*s ≤ 3*a+10 := by omega
  have h1 := Nat.pow_le_pow_left hi 2
  nlinarith only [h1,he,hu,lo,hs]

private lemma no_threes {x : ℕ} (hx : UsesDigits x) (hy : UsesDigits (x^2)) (n e : ℕ)
    (hs : 10 ≤ (10 : ℕ)^n)
    (ha : 3*(x/10^e)+1 = 10^n)
    (hb : 9*(x^2/10^(n+2*e))+1 = 10^n) : False := by
  induction e generalizing n with
  | zero =>
    simp only [pow_zero, Nat.div_one, mul_zero, add_zero] at ha hb
    have h1 := congrArg (fun w : ℕ => w^2) ha
    have h2 := congrArg (fun w : ℕ => w*10^n) hb
    have h3 := Nat.div_mul_le_self (x^2) (10^n)
    nlinarith only [h1,h2,h3,ha,hs]
  | succ e ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at ha
    rw [show n+2*(e+1) = n+1+2*e+1 by omega, pow_succ (10 : ℕ),
      ← Nat.div_div_eq_div_mul] at hb
    have ⟨hl,hu⟩ := compatible hx hy (n+1) e
    rw [pow_succ (10 : ℕ) n] at hl hu
    obtain ⟨ha',hb'⟩ := forced hs ha hb (digit hx e).2 (digit hy (n+1+2*e)).1 hl hu
    apply ih (n+1)
    · rw [pow_succ]; omega
    · rw [pow_succ (10 : ℕ) n]; exact ha'
    · rw [pow_succ (10 : ℕ) n]; exact hb'

lemma leading_prefix : ∀ x : ℕ, 10^10 ≤ x → UsesDigits x → UsesDigits (x^2) →
    ∃ e : ℕ, x / 10^e = 11141 := by
  intro x hx hr hs
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 10) hx
  let e := Nat.log 10 x - 5
  have he : 6+e = (Nat.log 10 x).succ := by dsimp [e]; omega
  have lo : 10^(6+e) ≤ 10*x := by
    rw [he, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 10 (Nat.pow_log_le_self 10 (by omega))
  have hi : x < 10^(6+e) := by
    rw [he]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
  have h := mem_rows hr hs 6 e lo hi
  rw [six] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨ha,_⟩ | ⟨ha,_⟩ | ⟨ha,hb⟩
  · exact ⟨e+1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, ha]⟩
  · exact ⟨e+1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, ha]⟩
  · exact (no_threes hr hs 6 e (by decide) (by rw [ha]; decide) (by rw [hb]; decide)).elim

end DecimalHead

theorem OMA.solution : OMA.R_oeis_a136967_R1_H1_R1_H1_R1.H1 := by
  exact DecimalHead.leading_prefix
