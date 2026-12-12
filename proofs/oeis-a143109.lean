import OMAStatements.S_oeis_a143109

-- Credit: @MMexicann
/-!
# Finiteness two degrees below the sharp bound

Background on sharp polynomials and families with fixed support:
J. Lebl and D. Lichtblau, https://arxiv.org/abs/0808.0284, sections 3–5.
Earlier work includes the canonical special case in desk note #1618045
by @darylmartis and the reduction R1 with its H1 proof.

Homogenize using the three exponents a, b and d-a-b. In each row,
multiplying by X-1 adds at least one sign variation, whereas subtracting a
single monomial removes at most two. At equality the sign of each interior
coefficient is forced by its predecessors.

If the coefficients could vary, follow a line of solutions to both ends of
the positive interval. The equality case fixes both pure powers. We can
therefore apply the sign test even at the other (possibly signed) points on
the line where a coefficient vanishes. Using all three pairs of exponents
rules out any third vanishing parameter, and two varying monomials alone
cannot give a dependence. The bounded set of supports is finite.
-/


noncomputable section
namespace OMA.A143109
abbrev Idx := Fin 2 →₀ ℕ
def Fits (s : Finset Idx) (p : Idx → ℝ) : Prop :=
  ∀ x y : ℝ, x + y = 1 → (∑ i ∈ s, p i * x^(i 0) * y^(i 1)) = 1
def Shape (d : ℕ) (s : Finset Idx) : Prop :=
  (d : ℤ) = 2 * (s.card : ℤ) - 5 ∧
  (∀ i ∈ s, 0 < i 0 + i 1 ∧ i 0 + i 1 ≤ d) ∧ (∃ i ∈ s, i 0 + i 1 = d)
def Corner (d : ℕ) (i : Idx) : Prop :=
  (i 0 = d ∧ i 1 = 0) ∨ (i 0 = 0 ∧ i 1 = d)
def Trimmed (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) : Prop :=
  (∀ i ∈ s, Corner d i → p i = 1) ∧
  ∀ i ∈ s, ¬ Corner d i → p i ≠ 0 → 0 < i 0 ∧ 0 < i 1 ∧ i 0 + i 1 < d
def Precedes (d : ℕ) (k : ℕ) (j i : Idx) : Prop :=
  (k = 0 ∧ j 0 ≤ i 0 ∧ j 1 ≤ i 1) ∨
  (k = 1 ∧ j 0 ≤ i 0 ∧ d - j 0 - j 1 ≤ d - i 0 - i 1) ∨
  (k = 2 ∧ j 1 ≤ i 1 ∧ d - j 0 - j 1 ≤ d - i 0 - i 1)

def Endpoints : Prop :=
  ∀ (d : ℕ) (s : Finset Idx) (p : Idx → ℝ), Shape d s → Fits s p →
    (∀ i ∈ s, 0 ≤ p i) → (∃ i ∈ s, i 0 + i 1 = d ∧ p i ≠ 0) →
    ∀ z ∈ s, p z = 0 → Trimmed d s p ∧ (∀ i ∈ s, p i = 0 → i = z) ∧
      (∃ i ∈ s, i 0 = d ∧ i 1 = 0) ∧ (∃ i ∈ s, i 0 = 0 ∧ i 1 = d)
def Signed : Prop :=
  ∀ (d : ℕ) (s : Finset Idx) (p : Idx → ℝ), Shape d s → Fits s p →
    Trimmed d s p → (∃ i ∈ s, i 0 = d ∧ i 1 = 0) → (∃ i ∈ s, i 0 = 0 ∧ i 1 = d) →
    (∀ i ∈ s, ¬ Corner d i → 0 < i 0 ∧ 0 < i 1 ∧ i 0 + i 1 < d) →
    ∀ z ∈ s, p z = 0 → ∀ i ∈ s, p i = 0 → i = z
def Compare : Prop :=
  ∀ (d : ℕ) (s : Finset Idx) (p q : Idx → ℝ), Shape d s → Fits s p → Fits s q →
    Trimmed d s p → Trimmed d s q →
    (∃ i ∈ s, i 0 = d ∧ i 1 = 0) → (∃ i ∈ s, i 0 = 0 ∧ i 1 = d) →
    (∀ i ∈ s, ¬ Corner d i → 0 < i 0 ∧ 0 < i 1 ∧ i 0 + i 1 < d) →
    (∃ i ∈ s, p i = 0) → (∃ i ∈ s, q i = 0) →
    ∀ i ∈ s, p i ≠ 0 → q i ≠ 0 → ∀ k : ℕ, k ≤ 2 →
      (∀ j ∈ s, j ≠ i → Precedes d k j i → p j = q j) → 0 < p i * q i

open Polynomial

def incoming (s : Finset Idx) (a b : Idx → ℕ) (u : Idx → ℝ) (n : ℕ) : ℝ[X] :=
  (X - 1)^n - ∑ j ∈ s.filter (fun j => a j + b j < n),
    C (u j) * X^(a j) * (X - 1)^(n - (a j + b j))

def Outlay (d : ℕ) (s : Finset Idx) (a b : Idx → ℕ) (u : Idx → ℝ) : Prop :=
  (∀ i ∈ s, 0 < a i + b i ∧ a i + b i ≤ d) ∧
  (∀ i ∈ s, ∀ j ∈ s, a i = a j → b i = b j → i = j) ∧
  (∃ i ∈ s, a i + b i = d ∧ u i ≠ 0) ∧
  ((X - 1)^d = ∑ i ∈ s, C (u i) * X^(a i) * (X - 1)^(d - (a i + b i))) ∧
  ((∀ i ∈ s, 0 ≤ (-1 : ℝ)^(b i) * u i) ∨ (∀ i ∈ s, a i + b i < d → 0 < a i))

def Sharp : Prop :=
  ∀ (d : ℕ) (s : Finset Idx) (a b : Idx → ℕ) (u : Idx → ℝ),
   (d : ℤ) = 2 * (s.card : ℤ) - 5 → Outlay d s a b u →
   ∀ z ∈ s, u z = 0 →
   (∀ i ∈ s, u i = 0 → i = z) ∧
   ((s.filter (fun i => a i + b i = d ∧ u i ≠ 0)).card = 2) ∧
   ∀ i ∈ s, u i ≠ 0 → a i + b i < d →
      0 < a i ∧ 0 < b i ∧
       0 < u i * (incoming s a b u (a i + b i)).coeff (a i)

section
open SignType

-- The coefficient-list definition from Mathlib.Algebra.Polynomial.RuleOfSigns
-- (Alex Meiburg, Apache 2.0), specialized to arbitrary real lists.
private def variations (s : List ℝ) : ℕ :=
  (((s.map sign).filter (· ≠ 0)).destutter (· ≠ ·)).length - 1

@[local simp] private theorem variations_nil : variations [] = 0 := rfl

@[local simp] private theorem variations_singleton (x : ℝ) : variations [x] = 0 := by
  by_cases hx : x = 0 <;> simp [variations, hx]

@[local simp] private theorem variations_zero_cons (r : List ℝ) :
    variations (0 :: r) = variations r := by
  simp [variations]

@[local simp] private theorem variations_cons_zero_cons (x : ℝ) (r : List ℝ) :
    variations (x :: 0 :: r) = variations (x :: r) := by
  simp [variations, List.filter]

private theorem variations_cons_cons_of_ne_zero {x y : ℝ} (r : List ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    variations (x :: y :: r) = variations (y :: r) + (if sign x = sign y then 0 else 1) := by
  have hx' : sign x ≠ 0 := by simp [hx]
  have hy' : sign y ≠ 0 := by simp [hy]
  have hn := List.destutter'_ne_nil ((r.map sign).filter (· ≠ 0)) (· ≠ ·) (a := sign y)
  have hl := List.length_pos_iff.mpr hn
  simp only [variations, List.map_cons, List.filter_cons, decide_eq_true hx',
    decide_eq_true hy', ↓reduceIte, List.destutter_cons', List.destutter'_cons]
  by_cases h : sign x = sign y
  · simp [h]
  · rw [if_pos h, if_neg h, List.length_cons]
    omega

private theorem variations_congr {l r : List ℝ} (h : l.map sign = r.map sign) :
    variations l = variations r := by
  unfold variations
  rw [h]

private theorem vcons (x : ℝ) (s : List ℝ) :
    variations s ≤ variations (x :: s) ∧
    variations (x :: s) ≤ variations s + 1 := by
  by_cases hx : x = 0
  · simp [hx]
  induction s with
  | nil => simp
  | cons y s ih =>
    by_cases hy : y = 0
    · simpa [hy] using ih
    rw [variations_cons_cons_of_ne_zero s hx hy]
    split <;> omega

private theorem vjoin (l r : List ℝ) :
    variations l + variations r ≤ variations (l ++ r) ∧
    variations (l ++ r) ≤ variations l + variations r + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x = 0
    · simpa [hx] using ih
    revert ih
    induction l with
    | nil => intro _; simpa using vcons x r
    | cons y l ih =>
      intro hh
      by_cases hy : y = 0
      · simp only [hy, List.cons_append, variations_zero_cons, variations_cons_zero_cons] at hh ⊢
        exact ih hh
      rw [List.cons_append, List.cons_append,
        variations_cons_cons_of_ne_zero l hx hy,
        variations_cons_cons_of_ne_zero (l ++ r) hx hy]
      rw [List.cons_append] at hh
      omega

private theorem vjump (l r : List ℝ) (x c : ℝ) :
    variations (l ++ x :: r) ≤ variations (l ++ (x - c) :: r) + 2 ∧
    (variations (l ++ x :: r) = variations (l ++ (x - c) :: r) + 2 →
      l ≠ [] ∧ r ≠ [] ∧ 0 < c * x) := by
  have H := vjoin l (x :: r)
  have K := vjoin l ((x - c) :: r)
  have I := vcons x r
  have J := vcons (x - c) r
  refine ⟨by omega, fun h => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hl
    simp only [hl, List.nil_append] at h
    omega
  · intro hr
    simp only [hr, variations_singleton] at I J H K h
    omega
  · by_contra! hbad
    by_cases hx : x = 0
    · subst x
      simp only [variations_zero_cons] at H
      omega
    have he : sign x = sign (x - c) := by
      rcases lt_or_gt_of_ne hx with hx | hx
      · have : 0 ≤ c := by nlinarith
        rw [sign_neg hx, sign_neg (show x - c < 0 by linarith)]
      · have : c ≤ 0 := by nlinarith
        rw [sign_pos hx, sign_pos (show 0 < x - c by linarith)]
    have vv : variations (l ++ x :: r) = variations (l ++ (x - c) :: r) :=
      variations_congr (by simp [he])
    omega

private def vals (P : ℝ[X]) (m : ℕ) := (List.range m).reverse.map P.coeff

private theorem vpad {P : ℝ[X]} {n : ℕ} (h : P.natDegree ≤ n) :
    variations (vals P (n+1)) = P.signVariations := by
  by_cases hp : P = 0
  · subst P
    induction n with
    | zero => simp [vals]
    | succ n ih =>
      simp only [vals, List.range_succ, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
        coeff_zero, variations_zero_cons] at *
      simpa using ih
  induction n, h using Nat.le_induction with
  | base =>
    change variations (vals P (P.natDegree + 1)) = variations P.coeffList
    simp only [vals, coeffList, withBotSucc_degree_eq_natDegree_add_one hp]
  | succ n hn ih =>
    unfold vals
    rw [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, coeff_eq_zero_of_natDegree_lt (by omega),
      variations_zero_cons]
    exact ih
private theorem split_range {i n : ℕ} (hi : i ≤ n) :
    ∃ l : List ℕ, (List.range (n+1)).reverse = l ++ i :: (List.range i).reverse ∧
      (∀ j ∈ l, i < j) ∧ (l ≠ [] → i < n) := by
  induction n, hi using Nat.le_induction with
  | base => exact ⟨[], by simp [List.range_succ], by simp, by simp⟩
  | succ n hn ih =>
    obtain ⟨l, hl, h₁, h₂⟩ := ih
    refine ⟨(n+1) :: l, ?_, ?_, by omega⟩
    · rw [List.range_succ, List.reverse_append, hl]
      simp
    · simpa using And.intro (show i < n+1 by omega) h₁

private theorem edit {i n : ℕ} (hi : i ≤ n) (P : ℝ[X]) (h : P.natDegree ≤ n) (c : ℝ) :
    P.signVariations ≤ (P - C c * X^i).signVariations + 2 ∧
    (P.signVariations = (P - C c * X^i).signVariations + 2 →
      0 < i ∧ i < n ∧ 0 < c * P.coeff i) := by
  have hd : (P - C c * X^i).natDegree ≤ n :=
    (natDegree_sub_le ..).trans (max_le h ((natDegree_C_mul_X_pow_le c i).trans hi))
  rw [← vpad h, ← vpad hd]
  obtain ⟨l, hl, hw, hn⟩ := split_range hi
  let Q := P - C c * X^i
  have hm (r : List ℕ) (hr : i ∉ r) : r.map Q.coeff = r.map P.coeff := by
    refine List.map_congr_left fun j hj => ?_
    have hne : i ≠ j := by rintro rfl; contradiction
    simp [Q, hne.symm]
  have hu : i ∉ l := fun hmem => lt_irrefl i (hw i hmem)
  have hl' : l.map Q.coeff = l.map P.coeff := hm l hu
  have hr' := hm (List.range i).reverse (by simp)
  have hq : Q.coeff i = P.coeff i - c := by simp [Q]
  unfold Q at hl' hr' hq
  simp only [vals, hl, List.map_append, List.map_cons, hl', hr', hq]
  have hj := vjump (l.map P.coeff) ((List.range i).reverse.map P.coeff) (P.coeff i) c
  refine ⟨hj.1, fun he => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hj.2 he
  refine ⟨?_, hn (fun h => h1 (by simp [h])), h3⟩
  exact Nat.pos_of_ne_zero (fun e => h2 (by simp [e]))

private theorem length_bound (P : ℝ[X]) (hP : P ≠ 0) :
    P.signVariations + 1 ≤ P.support.card := by
  by_cases h : P.eraseLead = 0
  · have hm := P.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [h, zero_add] at hm
    rw [← card_support_eraseLead_add_one hP, h, ← hm]
    simp
  · have ih := length_bound P.eraseLead h
    have hc := card_support_eraseLead_add_one hP
    have he := signVariations_le_eraseLead_succ P
    omega
termination_by P.support.card
decreasing_by have := card_support_eraseLead_add_one hP; omega



private theorem vlayer (T : Finset Idx) (a : Idx → ℕ) (u : Idx → ℝ)
    (n : ℕ) (ha : ∀ i ∈ T, a i ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ n) :
    P.signVariations ≤ (P - ∑ i ∈ T, C (u i) * X^(a i)).signVariations + 2*T.card := by
  classical
  induction T using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i T hi ih =>
    have hn := ha i (by simp)
    have hh := (edit hn P hP (u i)).1
    have hc : (P - C (u i) * X^(a i)).natDegree ≤ n :=
      (natDegree_sub_le ..).trans (max_le hP ((natDegree_C_mul_X_pow_le _ _).trans hn))
    have ht := ih (fun j hj => ha j (by simp [hj])) _ hc
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← sub_sub]
    omega

private theorem tight_layer (T : Finset Idx) (a : Idx → ℕ) (u : Idx → ℝ)
    (n : ℕ) (ha : ∀ i ∈ T, a i ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ n)
    (he : P.signVariations = (P - ∑ i ∈ T, C (u i) * X^(a i)).signVariations + 2*T.card)
    (i : Idx) (hi : i ∈ T) : 0 < a i ∧ a i < n ∧ 0 < u i * P.coeff (a i) := by
  classical
  have hn := ha i hi
  have hc : (P - C (u i) * X^(a i)).natDegree ≤ n :=
    (natDegree_sub_le ..).trans (max_le hP ((natDegree_C_mul_X_pow_le _ _).trans hn))
  have ht := vlayer (T.erase i) a u n (fun j hj => ha j (Finset.mem_of_mem_erase hj)) _ hc
  have hh := edit hn P hP (u i)
  apply hh.2
  rw [← Finset.add_sum_erase _ (fun j => C (u j) * X^(a j)) hi, ← sub_sub] at he
  have hcard := Finset.card_erase_add_one hi
  omega

private theorem vtop (T : Finset Idx) (a : Idx → ℕ) (u : Idx → ℝ)
    (P : ℝ[X]) (h : P = ∑ i ∈ T, C (u i) * X^(a i))
    (hP : P ≠ 0) : P.signVariations + 1 ≤ T.card := by
  classical
  have hh : P.support ⊆ T.image a := by
    intro m hm
    by_contra hb
    have hc : P.coeff m = 0 := by
      rw [h, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hn : m ≠ a j := fun he => hb (Finset.mem_image.mpr ⟨j,hj,he.symm⟩)
      simp [hn]
    exact (mem_support_iff.mp hm) hc
  exact (length_bound P hP).trans ((Finset.card_le_card hh).trans Finset.card_image_le)

end

private def part (a b : Idx → ℕ) (u : Idx → ℝ) (n : ℕ) (i : Idx) : ℝ[X] :=
  C (u i) * X^(a i) * (X - 1)^(n - (a i + b i))

private def low (s : Finset Idx) (a b : Idx → ℕ) (n : ℕ) :=
  s.filter (fun j => a j + b j < n)

private def rowIndices (s : Finset Idx) (a b : Idx → ℕ) (n : ℕ) :=
  s.filter (fun j => a j + b j = n)

private def layer (s : Finset Idx) (a b : Idx → ℕ) (u : Idx → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ rowIndices s a b n, C (u j) * X^(a j)

section
variable (s : Finset Idx) (a b : Idx → ℕ) (u : Idx → ℝ)

private theorem row_degree (n : ℕ) : (incoming s a b u n).natDegree ≤ n := by
  have hx : ((X - 1 : ℝ[X]) ^ n).natDegree ≤ n := by
    rw [natDegree_pow, show (X - 1 : ℝ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1:ℝ), mul_one]
  apply (natDegree_sub_le ..).trans
  refine max_le hx (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
  have ha := (Finset.mem_filter.mp hi).2
  apply (natDegree_mul_le ..).trans
  have hc := natDegree_C_mul_X_pow_le (u i) (a i)
  have he : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ℝ)
  rw [natDegree_pow, he]
  omega

private theorem split_level (n : ℕ) :
    low s a b (n+1) = low s a b n ∪ rowIndices s a b n ∧
    Disjoint (low s a b n) (rowIndices s a b n) := by
  constructor
  · ext i
    simp only [low, rowIndices, Finset.mem_union, Finset.mem_filter]
    grind
  · refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have h := (Finset.mem_filter.mp hi).2
    have e := (Finset.mem_filter.mp hj).2
    omega

private theorem next_row (n : ℕ) :
    incoming s a b u (n+1) =
      (X - 1) * (incoming s a b u n - layer s a b u n) := by
  have he : (∑ i ∈ low s a b (n+1), part a b u (n+1) i) =
      (X - 1) * ((∑ i ∈ low s a b n, part a b u n i) + layer s a b u n) := by
    rw [(split_level s a b n).1, Finset.sum_union (split_level s a b n).2,
      mul_add, Finset.mul_sum, layer, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have ht := (Finset.mem_filter.mp hi).2
      unfold part
      rw [show n + 1 - (a i + b i) = (n - (a i + b i)) + 1 by omega, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have ht := (Finset.mem_filter.mp hi).2
      unfold part
      rw [show n + 1 - (a i + b i) = 1 by omega, pow_one]
      ring
  change (X - 1)^(n+1) - (∑ i ∈ low s a b (n+1), part a b u (n+1) i) =
    (X - 1) * (((X-1)^n - (∑ i ∈ low s a b n, part a b u n i)) - layer s a b u n)
  rw [he, pow_succ]
  ring

private theorem final_row {d : ℕ} (h : Outlay d s a b u) :
    incoming s a b u d = layer s a b u d := by
  have hs : low s a b (d+1) = s := by
    exact Finset.filter_true_of_mem (fun i hi => Nat.lt_succ_of_le (h.1 i hi).2)
  have hz : incoming s a b u (d+1) = 0 := by
    change (X-1)^(d+1) - ∑ i ∈ low s a b (d+1), part a b u (d+1) i = 0
    rw [hs, sub_eq_zero, pow_succ, h.2.2.2.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd := (h.1 i hi).2
    unfold part
    rw [show d+1-(a i+b i) = d-(a i+b i)+1 by omega, pow_succ, mul_assoc]
  rw [next_row, mul_eq_zero] at hz
  exact sub_eq_zero.mp (hz.resolve_left (by simpa using (X_sub_C_ne_zero (1:ℝ))))

private theorem sign_eval_term {n : ℕ} {i : Idx} (hi : a i + b i ≤ n) :
    (-1:ℝ)^n * (part a b u n i).eval (-1) =
      ((-1:ℝ)^(b i) * u i) * 2^(n - (a i + b i)) := by
  unfold part
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_pow, eval_sub, eval_X, eval_one,
    show (-1:ℝ)-1 = -1 * 2 by norm_num, mul_pow]
  have hs : ((-1:ℝ)^n) * (-1)^(a i) * (-1)^(n - (a i + b i)) = (-1:ℝ)^(b i) := by
    rw [← pow_add, ← pow_add, show n + a i + (n - (a i + b i)) = 2 * (n - b i) + b i by omega,
      pow_add, pow_mul]
    norm_num
  rw [← hs]
  ring
end

section
variable {d : ℕ} {s : Finset Idx} {a b : Idx → ℕ} {u : Idx → ℝ}
private theorem row_ne_zero (h : Outlay d s a b u) (n : ℕ) (hn : n ≤ d) :
    incoming s a b u n ≠ 0 := by
  intro hz
  change (X - 1)^n - (∑ i ∈ low s a b n, part a b u n i) = 0 at hz
  rw [sub_eq_zero] at hz
  rcases h.2.2.2.2 with hp | hp
  · have hall := congrArg (fun P : ℝ[X] => P * (X-1)^(d-n)) hz

    rw [← pow_add, Nat.add_sub_of_le hn, h.2.2.2.1, Finset.sum_mul] at hall
    have he : (∑ i ∈ s, part a b u d i) = ∑ i ∈ low s a b n, part a b u d i := by
      refine hall.trans ?_
      refine Finset.sum_congr rfl fun i hi => ?_
      have ht := (Finset.mem_filter.mp hi).2
      unfold part
      rw [mul_assoc, ← pow_add, show n - (a i + b i) + (d-n) = d - (a i + b i) by omega]
    have hz' : ∑ i ∈ s.filter (fun i => ¬ a i + b i < n), part a b u d i = 0 := by
      have hh := Finset.sum_filter_add_sum_filter_not s (fun i => a i + b i < n) (part a b u d)
      unfold low at he
      rw [he] at hh
      exact add_eq_left.mp hh
    have hv := congrArg (fun P : ℝ[X] => (-1:ℝ)^d * P.eval (-1)) hz'

    rw [eval_finsetSum, Finset.mul_sum, eval_zero, mul_zero] at hv
    refine (ne_of_gt (Finset.sum_pos' ?_ ?_)) hv
    · intro i hi
      have hmem := (Finset.mem_filter.mp hi).1
      rw [sign_eval_term a b u (h.1 i hmem).2]
      exact mul_nonneg (hp i hmem) (by positivity)
    · obtain ⟨i,hi,ht,hu⟩ := h.2.2.1
      refine ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩, ?_⟩
      rw [sign_eval_term a b u (h.1 i hi).2]
      exact mul_pos (lt_of_le_of_ne (hp i hi)
        (Ne.symm (mul_ne_zero (by simp) hu))) (by positivity)
  · have hv := congrArg (fun P : ℝ[X] => P.eval 0) hz

    rw [eval_pow, eval_sub, eval_X, eval_one, eval_finsetSum] at hv
    have hne : (0 - 1 : ℝ)^n ≠ 0 := by simp
    apply hne
    refine hv.trans (Finset.sum_eq_zero fun j hj => ?_)
    obtain ⟨hjs,ht⟩ := Finset.mem_filter.mp hj
    have hn0 : a j ≠ 0 := (hp j hjs (by omega)).ne'
    simp [part, hn0]

private theorem row_step (h : Outlay d s a b u) (n : ℕ) (hn : n < d) :
    (incoming s a b u n - layer s a b u n).signVariations + 1 ≤
       (incoming s a b u (n+1)).signVariations := by
  have hh := row_ne_zero h (n+1) hn
  rw [next_row] at hh ⊢
  simpa using succ_signVariations_le_X_sub_C_mul (show (0:ℝ)<1 by norm_num) (right_ne_zero_of_mul hh)

private theorem main_bound (h : Outlay d s a b u) (n : ℕ) (hn : n ≤ d) :
    n ≤ (incoming s a b u n).signVariations + 2 * (low s a b n).card ∧
    (n = (incoming s a b u n).signVariations + 2 * (low s a b n).card →
      ∀ i ∈ low s a b n,
        0 < a i ∧ 0 < b i ∧
          0 < u i * (incoming s a b u (a i + b i)).coeff (a i)) := by
  induction n with
  | zero => simp [low]
  | succ n ih =>
    have ih' := ih (by omega)
    have hv := row_step h n hn
    have ha : ∀ i ∈ rowIndices s a b n, a i ≤ n := by
      intro i hi
      have he := (Finset.mem_filter.mp hi).2
      omega
    have hp := vlayer (rowIndices s a b n) a u n ha _ (row_degree s a b u n)
    unfold layer at hv
    rw [(split_level s a b n).1, Finset.card_union_of_disjoint (split_level s a b n).2]
    refine ⟨by omega, fun he i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hi | hi
    · exact ih'.2 (by omega) i hi
    · have hq := tight_layer (rowIndices s a b n) a u n ha _ (row_degree s a b u n)
      have hd := (Finset.mem_filter.mp hi).2
      rw [hd]

      have ht := hq (by omega) i hi
      exact ⟨ht.1, by omega, ht.2.2⟩
end

theorem sharp : Sharp := by
  classical
  intro d s a b u hd h z hz hz0
  let T := s.filter (fun i => u i ≠ 0)
  have ht : T ⊆ s := Finset.filter_subset _ _
  have he : T ⊆ s.erase z := by
    intro i hi
    have hu := (Finset.mem_filter.mp hi).2
    exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction, ht hi⟩
  have hc := Finset.card_le_card he
  have hcz := Finset.card_erase_add_one hz
  have hT : Outlay d T a b u := by
    refine ⟨fun i hi => h.1 i (ht hi), fun i hi j hj => h.2.1 i (ht hi) j (ht hj), ?_, ?_, ?_⟩
    · obtain ⟨i,hi,hu,hn⟩ := h.2.2.1
      exact ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩, hu, hn⟩
    · rw [h.2.2.2.1]
      refine (Finset.sum_subset ht fun i hi hn => ?_).symm
      have hu : u i = 0 := by
        by_contra hb
        exact hn (Finset.mem_filter.mpr ⟨hi,hb⟩)
      simp [hu]
    · rcases h.2.2.2.2 with hp | hp
      · exact Or.inl (fun i hi => hp i (ht hi))
      · exact Or.inr (fun i hi => hp i (ht hi))
  have hfull : low T a b (d+1) = T := by
    exact Finset.filter_true_of_mem (fun i hi => Nat.lt_succ_of_le (hT.1 i hi).2)
  have htot : (low T a b d).card + (rowIndices T a b d).card = T.card := by
    rw [← Finset.card_union_of_disjoint (split_level T a b d).2, ← (split_level T a b d).1, hfull]
  have hfinal := vtop (rowIndices T a b d) a u _ (final_row T a b u hT) (row_ne_zero hT d le_rfl)
  have hdpos : 0 < d := by
    obtain ⟨i,hi,hh,_⟩ := h.2.2.1
    exact hh ▸ (h.1 i hi).1
  have hlast : 1 ≤ (incoming T a b u d).signVariations := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hdpos.ne'
    have hh := row_step hT n (by omega)
    exact le_trans (Nat.succ_le_succ (Nat.zero_le _)) hh
  have hb := main_bound hT d le_rfl
  have htight : T = s.erase z := Finset.eq_of_subset_of_card_le he (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi hi0
    by_contra hne
    have hiT : i ∈ T := htight.symm ▸ (Finset.mem_erase.mpr ⟨hne,hi⟩)
    exact (Finset.mem_filter.mp hiT).2 hi0
  · have eq : s.filter (fun i => a i + b i = d ∧ u i ≠ 0) = rowIndices T a b d := by
      ext i
      simp only [rowIndices, T, Finset.mem_filter]
      tauto
    rw [eq]
    omega
  · intro i hi hu hl
    have hiT : i ∈ low T a b d := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hu⟩,hl⟩
    have hrow (n : ℕ) : incoming s a b u n = incoming T a b u n := by
      unfold incoming
      congr 1
      refine (Finset.sum_subset (Finset.filter_subset_filter _ ht) fun j hj hn => ?_).symm
      have hu' : u j = 0 := by
        by_contra hne
        obtain ⟨hjs,hj'⟩ := Finset.mem_filter.mp hj
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hjs, hne⟩, hj'⟩)
      simp [hu']
    rw [hrow]
    exact hb.2 (by omega) i hiT

lemma exponents_ext {i j : Idx} (ha : i 0 = j 0) (hb : i 1 = j 1) : i = j := by
  apply Finsupp.ext
  intro t
  fin_cases t
  · exact ha
  · exact hb

lemma std_poly (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) (h : Shape d s) (hf : Fits s p) :
    (X - 1 : ℝ[X]) ^ d = ∑ i ∈ s, C ((-1 : ℝ)^(i 1)*p i) * X^(i 0) *
        (X-1)^(d-(i 0+i 1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1 : ℝ)).mono
  intro t ht
  have hn : t - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  change Polynomial.eval t _ = Polynomial.eval t _
  simp only [eval_finsetSum, eval_pow, eval_mul, eval_C, eval_sub, eval_X, eval_one]
  have line := hf (t/(t-1)) ((-1)/(t-1)) (by rw [← add_div, ← sub_eq_add_neg, div_self hn])
  calc
    (t - 1)^d = (∑ i ∈ s, p i * (t / (t-1))^(i 0) * ((-1)/(t-1))^(i 1)) * (t-1)^d := by
      rw [line, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have e : (t-1)^d = (t-1)^(i 0) * (t-1)^(i 1) * (t-1)^(d-(i 0+i 1)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (h.2.1 i hi).2]
      rw [e, div_pow, div_pow]
      field_simp

lemma std_general (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) (h : Shape d s) (hf : Fits s p)
    (htop : ∃ i ∈ s, i 0 + i 1 = d ∧ p i ≠ 0)
    (hside : (∀ i ∈ s, 0 ≤ p i) ∨ (∀ i ∈ s, i 0 + i 1 < d → 0 < i 0)) :
    Outlay d s (fun i => i 0) (fun i => i 1) (fun i => (-1:ℝ)^(i 1)*p i) := by
  refine ⟨h.2.1, fun _ _ _ _ => exponents_ext, ?_, std_poly d s p h hf, ?_⟩
  · obtain ⟨i, hi, ht, hp⟩ := htop
    exact ⟨i, hi, ht, mul_ne_zero (by simp) hp⟩
  · rcases hside with hpos | hside
    · left
      intro i hi
      rw [← mul_assoc, ← mul_pow]
      simpa using hpos i hi
    · exact Or.inr hside

theorem outlay_std (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) (h : Shape d s) (hf : Fits s p)
    (hpos : ∀ i ∈ s, 0 ≤ p i) (htop : ∃ i ∈ s, i 0 + i 1 = d ∧ p i ≠ 0) :
    Outlay d s (fun i => i 0) (fun i => i 1) (fun i => (-1:ℝ)^(i 1)*p i) :=
  std_general d s p h hf htop (.inl hpos)

lemma std_trimmed (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) (h : Shape d s) (hf : Fits s p)
    (hp : Trimmed d s p) (hx : ∃ i ∈ s, i 0 = d ∧ i 1 = 0)
    (hint : ∀ i ∈ s, ¬ Corner d i → 0 < i 0 ∧ 0 < i 1 ∧ i 0 + i 1 < d) :
    Outlay d s (fun i => i 0) (fun i => i 1) (fun i => (-1:ℝ)^(i 1)*p i) := by
  apply std_general d s p h hf
  · obtain ⟨i, hi, hi0, hi1⟩ := hx
    exact ⟨i, hi, by omega, by rw [hp.1 i hi (.inl ⟨hi0,hi1⟩)]; exact one_ne_zero⟩
  · right
    intro i hi ht
    exact (hint i hi (by unfold Corner; omega)).1

theorem signed_of_sharp (h : Sharp) : Signed := by
  intro d s p hs hf hp hx _ hint z hz hzp i hi hip
  have o := std_trimmed d s p hs hf hp hx hint
  exact (h d s _ _ _ hs.1 o z hz (by simp [hzp])).1 i hi (by simp [hip])

/-- The coefficient just before subtracting a spike depends only on less
    advanced exponents in the same pair of coordinates. -/
lemma incoming_same (s : Finset Idx) (a b : Idx → ℕ) (u v : Idx → ℝ) (i : Idx)
    (hag : ∀ j ∈ s, j ≠ i → a j ≤ a i → b j ≤ b i → u j = v j) :
    (incoming s a b u (a i + b i)).coeff (a i) =
    (incoming s a b v (a i + b i)).coeff (a i) := by
  simp only [incoming, coeff_sub, finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨hj, hlt⟩ := Finset.mem_filter.mp hj
  have hne : j ≠ i := by rintro rfl; omega
  by_cases ha : a j ≤ a i
  · by_cases hb : b j ≤ b i
    · rw [hag j hj hne ha hb]
    have hz : ((X - 1 : ℝ[X])^(a i + b i - (a j + b j))).coeff (a i - a j) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have hg : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
      rw [natDegree_pow, hg, mul_one]
      omega
    simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos ha, hz, mul_zero]
  · simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg ha, mul_zero]

lemma compare_rows (h : Sharp) (d : ℕ) (s : Finset Idx) (a b : Idx → ℕ)
    (p q w : Idx → ℝ) (hw : ∀ i, w i ≠ 0) (hs : Shape d s)
    (op : Outlay d s a b (fun j => w j * p j)) (oq : Outlay d s a b (fun j => w j * q j))
    (zp : ∃ i ∈ s, p i = 0) (zq : ∃ i ∈ s, q i = 0)
    (i : Idx) (hi : i ∈ s) (hip : p i ≠ 0) (hiq : q i ≠ 0) (hlt : a i + b i < d)
    (hag : ∀ j ∈ s, j ≠ i → a j ≤ a i → b j ≤ b i → p j = q j) :
    0 < p i * q i := by
  obtain ⟨x, hx, hxp⟩ := zp
  obtain ⟨y, hy, hyq⟩ := zq
  have hp := ((h d s _ _ _ hs.1 op x hx (by simp [hxp])).2.2 i hi
    (mul_ne_zero (hw i) hip) hlt).2.2
  have hq := ((h d s _ _ _ hs.1 oq y hy (by simp [hyq])).2.2 i hi
    (mul_ne_zero (hw i) hiq) hlt).2.2
  have he := incoming_same s a b (fun j => w j * p j) (fun j => w j * q j) i
    (fun j hj hji ha hb => congrArg (w j * ·) (hag j hj hji ha hb))
  rw [he] at hp
  let r := w i * (incoming s a b (fun j => w j * q j) (a i + b i)).coeff (a i)
  have ep : 0 < p i * r := by simpa only [r, ← mul_assoc, mul_comm (p i) (w i)] using hp
  have eq : 0 < q i * r := by simpa only [r, ← mul_assoc, mul_comm (q i) (w i)] using hq
  rcases mul_pos_iff.mp ep with ⟨hp', hr⟩ | ⟨hp', hr⟩ <;>
    rcases mul_pos_iff.mp eq with ⟨hq', hr'⟩ | ⟨hq', hr'⟩
  · exact mul_pos hp' hq'
  · exact (lt_asymm hr hr').elim
  · exact (lt_asymm hr hr').elim
  · exact mul_pos_of_neg_of_neg hp' hq'

/-- Swap the second exponent and the homogenizing exponent. The old pure
    power in the second coordinate now indexes the old constant term. -/
def thirdAxis (d : ℕ) (a b : Idx → ℕ) (i : Idx) : ℕ :=
  if b i = d then d else d - (a i + b i)

lemma odd_shape (d : ℕ) (s : Finset Idx) (hs : Shape d s) : Odd d := by
  have hc := hs.1
  exact ⟨s.card - 3, by omega⟩

lemma swap_poly (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) (a b : Idx → ℕ)
    (hs : Shape d s) (hdeg : ∀ i ∈ s, a i + b i ≤ d)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, a i = a j → b i = b j → i = j)
    (hz : ∃ z ∈ s, a z = 0 ∧ b z = d ∧ p z = 1)
    (hline : ∀ t : ℝ, (∑ i ∈ s, p i * t^(a i) * (1-t)^(b i)) = 1) :
    (X - 1 : ℝ[X]) ^ d = ∑ i ∈ s, C ((-1 : ℝ)^(b i)*p i) * X^(a i) *
        (X-1)^(d-(a i+thirdAxis d a b i)) := by
  obtain ⟨z, hz, za, zb, zval⟩ := hz
  have hn : (-1 : ℝ)^d = -1 := (odd_shape d s hs).neg_one_pow
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (1 : ℝ)).mono
  intro t _
  change Polynomial.eval t _ = Polynomial.eval t _
  simp only [eval_finsetSum, eval_pow, eval_mul, eval_C, eval_sub, eval_X, eval_one]
  have line := hline t
  rw [← Finset.add_sum_erase _ _ hz] at line ⊢
  have rest :
      (∑ i ∈ s.erase z, (-1 : ℝ)^(b i)*p i*t^(a i)*(t-1)^(d-(a i+thirdAxis d a b i))) =
      ∑ i ∈ s.erase z, p i * t^(a i) * (1-t)^(b i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
    have le := hdeg i his
    have hbd : b i ≠ d := fun he => hne (huniq i his z hz (by omega) (by omega))
    have hc : d-(a i+thirdAxis d a b i) = b i := by
      rw [thirdAxis, if_neg hbd]
      omega
    rw [hc, show 1 - t = (-1 : ℝ) * (t - 1) by ring, mul_pow]
    ring
  rw [rest, thirdAxis, if_pos zb, za, zb, zval, hn]
  have rev : (1 - t)^d = -1 * (t - 1)^d := by
    rw [show 1 - t = (-1 : ℝ) * (t - 1) by ring, mul_pow, hn]
  rw [za, zb, zval, rev] at line
  simp only [pow_zero, zero_add, Nat.sub_self, mul_one, one_mul] at line ⊢
  linarith

def Inside (d : ℕ) (a b : Idx → ℕ) (i : Idx) : Prop :=
  (a i = d ∧ b i = 0) ∨ (a i = 0 ∧ b i = d) ∨ (0 < a i ∧ 0 < b i ∧ a i+b i < d)

lemma swapped_outlay (d : ℕ) (s : Finset Idx) (a b : Idx → ℕ) (p : Idx → ℝ)
    (hs : Shape d s) (hint : ∀ i ∈ s, Inside d a b i)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, a i = a j → b i = b j → i = j)
    (hz : ∃ z ∈ s, a z = 0 ∧ b z = d ∧ p z = 1)
    (hline : ∀ t : ℝ, (∑ i ∈ s, p i * t^(a i) * (1-t)^(b i)) = 1) :
    Outlay d s a (thirdAxis d a b) (fun i => (-1:ℝ)^(b i)*p i) := by
  have hd : 0 < d := by have := hs.1; omega
  have hdeg (i : Idx) (hi : i ∈ s) : a i + b i ≤ d := by
    have H := hint i hi
    unfold Inside at H
    omega
  refine ⟨?_, ?_, ?_, swap_poly d s p a b hs hdeg huniq hz hline, .inr ?_⟩
  · intro i hi
    have H := hint i hi
    unfold Inside at H
    unfold thirdAxis
    split <;> omega
  · intro i hi j hj ha hb
    apply huniq i hi j hj ha
    have H := hint i hi
    have J := hint j hj
    unfold Inside at H J
    unfold thirdAxis at hb
    split_ifs at hb <;> omega
  · obtain ⟨z, hz, za, zb, zval⟩ := hz
    exact ⟨z, hz, by rw [thirdAxis, if_pos zb, za, zero_add], by simp [zval]⟩
  · intro i hi hlt
    have H := hint i hi
    unfold Inside at H
    unfold thirdAxis at hlt
    split at hlt <;> omega

theorem compare_of_sharp (h : Sharp) : Compare := by
  intro d s p q hs hf hg hp hq hx hy hint zp zq i hi hip hiq k hk hag
  by_cases hic : Corner d i
  · rw [hp.1 i hi hic, hq.1 i hi hic, one_mul]
    exact zero_lt_one
  obtain ⟨hi0, hi1, hi2⟩ := hint i hi hic
  interval_cases k
  · refine compare_rows h d s (fun j => j 0) (fun j => j 1) p q (fun j => (-1:ℝ)^(j 1))
      (by intro j; simp) hs (std_trimmed d s p hs hf hp hx hint)
      (std_trimmed d s q hs hg hq hx hint) zp zq i hi hip hiq hi2 ?_
    intro j hj hji ha hb
    exact hag j hj hji (.inl ⟨rfl,ha,hb⟩)
  · let a : Idx → ℕ := fun j => j 0
    let b : Idx → ℕ := fun j => j 1
    have H (j : Idx) (hj : j ∈ s) : Inside d a b j := by
      by_cases hjc : Corner d j
      · rcases hjc with L | R
        · exact .inl L
        · exact .inr (.inl R)
      · exact .inr (.inr (hint j hj hjc))
    have O (u : Idx → ℝ) (hu : Fits s u) (tu : Trimmed d s u) :
        Outlay d s a (thirdAxis d a b) (fun j => (-1:ℝ)^(b j)*u j) := by
      apply swapped_outlay d s a b u hs H (fun _ _ _ _ => exponents_ext)
      · obtain ⟨z, hz, za, zb⟩ := hy
        exact ⟨z, hz, za, zb, tu.1 z hz (.inr ⟨za,zb⟩)⟩
      · exact fun t => hu t (1-t) (by ring)
    refine compare_rows h d s a (thirdAxis d a b) p q (fun j => (-1:ℝ)^(b j))
      (by intro j; simp) hs (O p hf hp) (O q hg hq) zp zq i hi hip hiq ?_ ?_
    · simp only [thirdAxis, a, b]
      split <;> omega
    · intro j hj hji ha hb
      apply hag j hj hji
      refine .inr (.inl ⟨rfl, ha, ?_⟩)
      simp only [thirdAxis, a, b] at hb
      split_ifs at hb <;> omega
  · let a : Idx → ℕ := fun j => j 1
    let b : Idx → ℕ := fun j => j 0
    have H (j : Idx) (hj : j ∈ s) : Inside d a b j := by
      by_cases hjc : Corner d j
      · rcases hjc with ⟨L,R⟩ | ⟨L,R⟩
        · exact .inr (.inl ⟨R,L⟩)
        · exact .inl ⟨R,L⟩
      · obtain ⟨L,R,T⟩ := hint j hj hjc
        exact .inr (.inr ⟨R,L,by dsimp [a,b]; omega⟩)
    have O (u : Idx → ℝ) (hu : Fits s u) (tu : Trimmed d s u) :
        Outlay d s a (thirdAxis d a b) (fun j => (-1:ℝ)^(b j)*u j) := by
      apply swapped_outlay d s a b u hs H (fun _ _ _ _ h1 h0 => exponents_ext h0 h1)
      · obtain ⟨z, hz, zb, za⟩ := hx
        exact ⟨z, hz, za, zb, tu.1 z hz (.inl ⟨zb,za⟩)⟩
      · intro t
        refine Eq.trans ?_ (hu (1-t) t (by ring))
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp [a,b]
        ring
    refine compare_rows h d s a (thirdAxis d a b) p q (fun j => (-1:ℝ)^(b j))
      (by intro j; simp) hs (O p hf hp) (O q hg hq) zp zq i hi hip hiq ?_ ?_
    · simp only [thirdAxis, a, b]
      split <;> omega
    · intro j hj hji ha hb
      apply hag j hj hji
      refine .inr (.inr ⟨rfl, ha, ?_⟩)
      simp only [thirdAxis, a, b] at hb
      split_ifs at hb <;> omega

lemma pure_term (s : Finset Idx) (p : Idx → ℝ) (a b : Idx → ℕ) (d : ℕ)
    (hs : (∑ i ∈ s, p i * 0^(b i)) = 1)
    (hit : ∀ i ∈ s, p i ≠ 0 → b i = 0 → a i = d)
    (hu : ∀ i j, a i = a j → b i = b j → i = j) :
    ∃ i ∈ s, a i = d ∧ b i = 0 ∧ p i = 1 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
    (∑ i ∈ s, p i * 0^(b i)) ≠ 0 by rw [hs]; exact one_ne_zero)
  have imp (j : Idx) (hj : j ∈ s) (hn : p j * 0^(b j) ≠ 0) : a j = d ∧ b j = 0 := by
    have hbj : b j = 0 := by
      by_contra hb
      exact hn (by rw [zero_pow hb, mul_zero])
    exact ⟨hit j hj (left_ne_zero_of_mul hn) hbj,hbj⟩
  obtain ⟨ha,hb⟩ := imp i hi hne
  refine ⟨i,hi,ha,hb,?_⟩
  rw [Finset.sum_eq_single_of_mem i hi] at hs
  · simpa [hb] using hs
  · intro j hj hji
    by_contra hn
    obtain ⟨hja,hjb⟩ := imp j hj hn
    exact hji (hu j i (hja.trans ha.symm) (hjb.trans hb.symm))

theorem endpoints_of_sharp (h : Sharp) : Endpoints := by
  intro d s p hs hf hp ht z hz hzp
  have hd : 0 < d := by have := hs.1; omega
  have O := outlay_std d s p hs hf hp ht
  obtain ⟨hu, hcard, hrow⟩ := h d s _ _ _ hs.1 O z hz (by simp [hzp])
  have hint (i : Idx) (hi : i ∈ s) (hne : p i ≠ 0) (hlt : i 0 + i 1 < d) :
      0 < i 0 ∧ 0 < i 1 := by
    have H := hrow i hi (mul_ne_zero (by simp) hne) hlt
    exact ⟨H.1,H.2.1⟩
  obtain ⟨x, hx, hx0, hx1, px⟩ :=
    pure_term s p (fun i => i 0) (fun i => i 1) d
      (by simpa using hf 1 0 (by ring))
      (by
        intro i hi hne he
        have := (hs.2.1 i hi).2
        have := hint i hi hne
        omega) (fun _ _ => exponents_ext)
  obtain ⟨y, hy, hy1, hy0, py⟩ :=
    pure_term s p (fun i => i 1) (fun i => i 0) d
      (by simpa using hf 0 1 (by ring))
      (by
        intro i hi hne he
        have := (hs.2.1 i hi).2
        have := hint i hi hne
        omega) (fun _ _ h1 h0 => exponents_ext h0 h1)
  refine ⟨⟨?_, ?_⟩, ?_, ⟨x, hx, hx0, hx1⟩, ⟨y, hy, hy0, hy1⟩⟩
  · intro i _ hc
    rcases hc with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rwa [exponents_ext (ha.trans hx0.symm) (hb.trans hx1.symm)]
    · rwa [exponents_ext (ha.trans hy0.symm) (hb.trans hy1.symm)]
  · intro i hi hnc hne
    have hlt : i 0 + i 1 < d := by
      have hle := (hs.2.1 i hi).2
      by_contra hge
      have he : i 0 + i 1 = d := by omega
      have hxy : x ≠ y := by intro H; subst y; omega
      have hxi : x ≠ i := by rintro rfl; exact hnc (.inl ⟨hx0, hx1⟩)
      have hyi : y ≠ i := by rintro rfl; exact hnc (.inr ⟨hy0, hy1⟩)
      have hsub : ({x,y,i} : Finset Idx) ⊆ s.filter
          (fun j => j 0 + j 1 = d ∧ (-1:ℝ)^(j 1) * p j ≠ 0) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx, by omega, by simp [px]⟩
        · exact Finset.mem_filter.mpr ⟨hy, by omega, by simp [py]⟩
        · exact Finset.mem_filter.mpr ⟨hi, he, mul_ne_zero (by simp) hne⟩
      have hc := Finset.card_le_card hsub
      rw [hcard] at hc
      simp [hxy,hxi,hyi] at hc
    exact ⟨(hint i hi hne hlt).1,(hint i hi hne hlt).2,hlt⟩
  · exact fun i hi hi0 => hu i hi (by simp [hi0])

end OMA.A143109

namespace OMA.A143109

/-- Distinct normalized coefficient vectors differ in both directions. -/
private theorem not_dominated {s : Finset Idx} {p q : Idx → ℝ}
    (fp : Fits s p) (fq : Fits s q) (ne : ∃ i ∈ s, p i ≠ q i) :
    ∃ i ∈ s, p i < q i := by
  by_contra! h
  obtain ⟨i, hi, hne⟩ := ne
  have hp := fp (1/2) (1/2) (by norm_num)
  have hq := fq (1/2) (1/2) (by norm_num)
  have hl : (∑ j ∈ s, q j * (1/2)^(j 0) * (1/2)^(j 1)) <
      ∑ j ∈ s, p j * (1/2)^(j 0) * (1/2)^(j 1) := by
    refine Finset.sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (h j hj) (by positivity)) (by positivity)
    · exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right ((h i hi).lt_of_ne hne.symm) (by positivity)) (by positivity)
  exact (ne_of_lt hl) (hq.trans hp.symm)

private theorem monomial_order {a b : Idx} {A B : ℝ} (ha : 0 < A) (_hb : 0 < B)
    (hx : A * 2^(a 0) = B * 2^(b 0))
    (hy : A * 2^(a 1) = B * 2^(b 1))
    (hm : A * (1/2)^(a 0 + a 1) = B * (1/2)^(b 0 + b 1)) : B ≤ A := by
  by_contra! h
  have aux (i j : ℕ) (e : A * 2^i = B * 2^j) : j < i := by
    by_contra! hij
    exact (ne_of_lt (calc A * 2^i ≤ A * 2^j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hij) ha.le
      _ < B * 2^j := mul_lt_mul_of_pos_right h (by positivity))) e
  have i0 := aux _ _ hx
  have i1 := aux _ _ hy
  have lt : A * (1/2)^(a 0 + a 1) < B * (1/2)^(b 0 + b 1) := calc
    _ ≤ A * (1/2)^(b 0 + b 1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ha.le
    _ < _ := mul_lt_mul_of_pos_right h (by positivity)
  exact lt.ne hm

/-- Two distinct monomials are independent on x+y=1. Use absolute values
    at (2,-1), (-1,2), and (1/2,1/2) to separate their coefficients. -/
private theorem not_two {s : Finset Idx} {p q : Idx → ℝ}
    (fp : Fits s p) (fq : Fits s q) {a b : Idx}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hna : p a ≠ q a) (hnb : p b ≠ q b)
    (only : ∀ i ∈ s, p i ≠ q i → i = a ∨ i = b) : False := by
  classical
  let A := |p a - q a|
  let B := |p b - q b|
  have pa : 0 < A := abs_pos.mpr (sub_ne_zero.mpr hna)
  have pb : 0 < B := abs_pos.mpr (sub_ne_zero.mpr hnb)
  have eval (x y : ℝ) (h : x + y = 1) :
      A * |x|^(a 0) * |y|^(a 1) = B * |x|^(b 0) * |y|^(b 1) := by
    let f := fun i : Idx => (p i - q i) * x^(i 0) * y^(i 1)
    have hsum : (∑ i ∈ s, f i) = 0 := by
      simp only [f, sub_mul, Finset.sum_sub_distrib, fp x y h, fq x y h, sub_self]
    have htwo : (∑ i ∈ ({a,b} : Finset Idx), f i) = 0 := by
      rw [← hsum]
      refine Finset.sum_subset ?_ ?_
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ha
        · exact hb
      intro i hi hnot
      have eq : p i = q i := by
        by_contra he
        exact hnot (by simpa using only i hi he)
      simp [f, eq]
    rw [Finset.sum_pair hab] at htwo
    have e := congrArg abs (eq_neg_of_add_eq_zero_left htwo)
    simpa only [A, B, f, abs_neg, abs_mul, abs_pow] using e
  have hx : A * 2^(a 0) = B * 2^(b 0) := by
    simpa using eval 2 (-1) (by norm_num)
  have hy : A * 2^(a 1) = B * 2^(b 1) := by
    simpa using eval (-1) 2 (by norm_num)
  have hm : A * (1/2)^(a 0 + a 1) = B * (1/2)^(b 0 + b 1) := by
    simpa [pow_add, mul_assoc, abs_of_pos (show (0:ℝ) < 1 / 2 by norm_num)]
      using eval (1/2) (1/2) (by norm_num)
  have hAB : A = B := le_antisymm (monomial_order pb pa hx.symm hy.symm hm.symm)
    (monomial_order pa pb hx hy hm)
  rw [← hAB] at hx hy
  apply hab
  ext i
  have inj := (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
  fin_cases i
  · exact inj (mul_left_cancel₀ pa.ne' hx)
  · exact inj (mul_left_cancel₀ pa.ne' hy)


private theorem idx_eq {i j : Idx} (h : i 0 = j 0) (e : i 1 = j 1) : i = j := by
  ext k
  fin_cases k
  · exact h
  · exact e

private def position (d k : ℕ) (i : Idx) : ℕ :=
  if k = 0 then i 0 + i 1 else if k = 1 then d - i 1 else d - i 0

private theorem earlier {d k : ℕ} {a b c : Idx}
    (ha : a 0 + a 1 ≤ d) (hb : b 0 + b 1 ≤ d)
    (hab : Precedes d k a b) (hbc : Precedes d k b c) (hne : a ≠ b) :
    Precedes d k a c ∧ position d k a < position d k b := by
  have h : ¬ (a 0 = b 0 ∧ a 1 = b 1) := fun h => hne (idx_eq h.1 h.2)
  unfold Precedes at hab hbc ⊢
  unfold position
  rcases hab with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    simp at hbc ⊢ <;> omega

private theorem two_pairs {d : ℕ} {i a b : Idx}
    (hi : i 0 + i 1 ≤ d)
    (h : ∀ k : ℕ, k ≤ 2 → Precedes d k a i ∨ Precedes d k b i) :
    i = a ∨ i = b := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp [Precedes] at h0 h1 h2
  by_contra! hne
  have hna : ¬ (i 0 = a 0 ∧ i 1 = a 1) := fun h => hne.1 (idx_eq h.1 h.2)
  have hnb : ¬ (i 0 = b 0 ∧ i 1 = b 1) := fun h => hne.2 (idx_eq h.1 h.2)
  omega

/-- If every changing coefficient has opposite signs or vanishes, then the
    first changed term in any coordinate pair must be one of the two zeros.
    Every changed term lies above the same zero in two of the three orders. -/
private theorem two_zeros {d : ℕ} {s : Finset Idx} {p q : Idx → ℝ} {a b : Idx}
    (sh : Shape d s) (fp : Fits s p) (fq : Fits s q)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (za : p a = 0) (zb : q b = 0)
    (ua : ∀ i ∈ s, p i = 0 → i = a) (ub : ∀ i ∈ s, q i = 0 → i = b)
    (neg : ∀ i ∈ s, p i ≠ q i → p i * q i ≤ 0)
    (cmp : ∀ i ∈ s, p i ≠ 0 → q i ≠ 0 → ∀ k : ℕ, k ≤ 2 →
      (∀ j ∈ s, j ≠ i → Precedes d k j i → p j = q j) → 0 < p i * q i) : False := by
  classical
  refine not_two fp fq ha hb hab (fun h => hab (ub a ha (h.symm.trans za)))
    (fun h => hab (ua b hb (h.trans zb)).symm) ?_
  intro i hi hne
  apply two_pairs (sh.2.1 i hi).2
  intro k hk
  let T := s.filter (fun j => p j ≠ q j ∧ Precedes d k j i)
  have hii : Precedes d k i i := by unfold Precedes; omega
  have ht : i ∈ T := Finset.mem_filter.mpr ⟨hi, hne, hii⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image T (position d k) ⟨i, ht⟩
  obtain ⟨hjs, hdif, hji⟩ := Finset.mem_filter.mp hj
  by_cases hp : p j = 0
  · exact Or.inl (ua j hjs hp ▸ hji)
  by_cases hq : q j = 0
  · exact Or.inr (ub j hjs hq ▸ hji)
  exfalso
  apply (neg j hjs hdif).not_gt
  apply cmp j hjs hp hq k hk
  intro r hr hrj hrp
  by_contra hd
  obtain ⟨hri, hlt⟩ := earlier (sh.2.1 r hr).2 (sh.2.1 j hjs).2 hrp hji hrj
  exact hlt.not_ge (hmin r (Finset.mem_filter.mpr ⟨hr, hd, hri⟩))

private def top_present (d : ℕ) (s : Finset Idx) (p : Idx → ℝ) : Prop :=
  ∃ i ∈ s, i 0 + i 1 = d ∧ p i ≠ 0

private def boundary (d : ℕ) (s : Finset Idx) : Prop :=
  (∃ i ∈ s, i 0 = d ∧ i 1 = 0) ∧ (∃ i ∈ s, i 0 = 0 ∧ i 1 = d) ∧
  ∀ i ∈ s, ¬ Corner d i → 0 < i 0 ∧ 0 < i 1 ∧ i 0 + i 1 < d

private theorem need_axes {s : Finset Idx} {p : Idx → ℝ} (fp : Fits s p) :
    (∃ i ∈ s, p i ≠ 0 ∧ i 0 = 0) ∧ (∃ i ∈ s, p i ≠ 0 ∧ i 1 = 0) := by
  constructor
  · by_contra! h
    have e := fp 0 1 (by norm_num)
    apply zero_ne_one (α := ℝ)
    rw [← e]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hz : p i = 0
    · simp [hz]
    · simp [zero_pow (h i hi hz)]
  · by_contra! h
    have e := fp 1 0 (by norm_num)
    apply zero_ne_one (α := ℝ)
    rw [← e]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hz : p i = 0
    · simp [hz]
    · simp [zero_pow (h i hi hz)]

/-- If one endpoint retains a highest-degree term, the other does too.
    Otherwise its two axis witnesses would require two zeros in the first. -/
private theorem retain_top {d : ℕ} {s : Finset Idx} {p q : Idx → ℝ}
    (he : Endpoints) (sh : Shape d s) (fp : Fits s p) (fq : Fits s q)
    (np : ∀ i ∈ s, 0 ≤ p i) (zp : ∃ i ∈ s, p i = 0) (tp : top_present d s p) :
    top_present d s q := by
  obtain ⟨z, hz, ez⟩ := zp
  obtain ⟨t, u, _⟩ := he d s p sh fp np tp z hz ez
  obtain ⟨⟨a, ha, qa, ax⟩, ⟨b, hb, qb, by₀⟩⟩ := need_axes fq
  by_contra hn
  have vanish (i : Idx) (hi : i ∈ s) (qi : q i ≠ 0) (axis : i 0 = 0 ∨ i 1 = 0) :
      p i = 0 := by
    by_contra ne
    have nc : ¬ Corner d i := by
      intro c
      apply hn
      refine ⟨i, hi, ?_, qi⟩
      unfold Corner at c
      omega
    have := t.2 i hi nc ne
    omega
  have ea := u a ha (vanish a ha qa (Or.inl ax))
  have eb := u b hb (vanish b hb qb (Or.inr by₀))
  have h := (sh.2.1 z hz).1
  rw [ea] at ax
  rw [eb] at by₀
  omega

private theorem shared_boundary {d : ℕ} {s : Finset Idx} {p q : Idx → ℝ}
    (he : Endpoints) (sh : Shape d s) (fp : Fits s p) (fq : Fits s q)
    (np : ∀ i ∈ s, 0 ≤ p i) (nq : ∀ i ∈ s, 0 ≤ q i)
    (zp : ∃ i ∈ s, p i = 0) (zq : ∃ i ∈ s, q i = 0)
    (cover : ∀ i ∈ s, p i ≠ 0 ∨ q i ≠ 0) :
    boundary d s ∧ ∀ i ∈ s, Corner d i → p i = 1 ∧ q i = 1 := by
  obtain ⟨j, hj, hjd⟩ := sh.2.2
  have both : top_present d s p ∧ top_present d s q := by
    rcases cover j hj with h | h
    · have a : top_present d s p := ⟨j, hj, hjd, h⟩
      exact ⟨a, retain_top he sh fp fq np zp a⟩
    · have b : top_present d s q := ⟨j, hj, hjd, h⟩
      exact ⟨retain_top he sh fq fp nq zq b, b⟩
  obtain ⟨a, ha, ea⟩ := zp
  obtain ⟨b, hb, eb⟩ := zq
  obtain ⟨tp, _, c₀, c₁⟩ := he d s p sh fp np both.1 a ha ea
  have tq := (he d s q sh fq nq both.2 b hb eb).1
  refine ⟨⟨c₀, c₁, ?_⟩, fun i hi c => ⟨tp.1 i hi c, tq.1 i hi c⟩⟩
  intro i hi nc
  exact (cover i hi).elim (tp.2 i hi nc) (tq.2 i hi nc)
private def lineAt (p q : Idx → ℝ) (t : ℝ) (i : Idx) : ℝ := p i + t * (q i - p i)

private def vanishing (p q : Idx → ℝ) (i : Idx) : ℝ := -p i / (q i - p i)

private theorem line_fits {s : Finset Idx} {p q : Idx → ℝ}
    (fp : Fits s p) (fq : Fits s q) (t : ℝ) : Fits s (lineAt p q t) := by
  intro x y h
  calc
    _ = ∑ i ∈ s, (p i * x^(i 0) * y^(i 1) +
        t * (q i * x^(i 0) * y^(i 1) - p i * x^(i 0) * y^(i 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold lineAt
      ring
    _ = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      fp x y h, fq x y h]; ring
private theorem at_zero {p q : Idx → ℝ} {i : Idx} (hne : p i ≠ q i) :
    lineAt p q (vanishing p q i) i = 0 := by
  unfold lineAt vanishing
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)]
  ring

private theorem fixed {p q : Idx → ℝ} {i : Idx} {t u : ℝ}
    (htu : t ≠ u) (eq : lineAt p q t i = lineAt p q u i) : p i = q i := by
  unfold lineAt at eq
  have eq' := add_left_cancel eq
  by_contra hn
  exact htu (mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hn)) eq')

private theorem low_pos {p q : Idx → ℝ} {i : Idx} (hp : 0 < p i) (h : p i < q i) :
    vanishing p q i < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (sub_pos.mpr h)

private theorem high_pos {p q : Idx → ℝ} {i : Idx} (hp : 0 < p i) (h : q i < p i) :
    0 < vanishing p q i := div_pos_of_neg_of_neg (neg_lt_zero.mpr hp) (sub_neg.mpr h)

private theorem between_pos {p q : Idx → ℝ} {i : Idx} {L R t : ℝ} (hp : 0 < p i)
    (lo : p i < q i → vanishing p q i ≤ L)
    (hi : q i < p i → R ≤ vanishing p q i)
    (ht : L ≤ t) (ht' : t ≤ R) : 0 ≤ lineAt p q t i := by
  rcases lt_trichotomy (p i) (q i) with h | h | h
  · rw [← at_zero h.ne]
    exact add_le_add_right
      (mul_le_mul_of_nonneg_right ((lo h).trans ht) (sub_nonneg.mpr h.le)) _
  · simpa [lineAt, h] using hp.le
  · rw [← at_zero h.ne']
    exact add_le_add_right
      (mul_le_mul_of_nonpos_right (ht'.trans (hi h)) (sub_nonpos.mpr h.le)) _

private theorem outside_neg {p q : Idx → ℝ} {i : Idx} {L R : ℝ} (h : p i ≠ q i)
    (hlo : L ≤ vanishing p q i) (hhi : vanishing p q i ≤ R) :
    lineAt p q L i * lineAt p q R i ≤ 0 := by
  have hz := at_zero h
  unfold lineAt at hz ⊢
  rcases le_total (p i) (q i) with hn | hn
  · apply mul_nonpos_of_nonpos_of_nonneg
    · linarith only [hz, mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hn)]
    · linarith only [hz, mul_le_mul_of_nonneg_right hhi (sub_nonneg.mpr hn)]
  · apply mul_nonpos_of_nonneg_of_nonpos
    · linarith only [hz, mul_le_mul_of_nonpos_right hlo (sub_nonpos.mpr hn)]
    · linarith only [hz, mul_le_mul_of_nonpos_right hhi (sub_nonpos.mpr hn)]


/-- Use the nearest vanishing parameter on either side of zero. Both endpoint
    vectors remain nonnegative, so the common boundary data hold on the whole line. -/
private theorem all_trimmed {d : ℕ} {s : Finset Idx} {p q : Idx → ℝ}
    (he : Endpoints) (sh : Shape d s) (fp : Fits s p) (fq : Fits s q)
    (hp : ∀ i ∈ s, 0 < p i) (ne : ∃ i ∈ s, p i ≠ q i) :
    boundary d s ∧ ∀ t : ℝ, Trimmed d s (lineAt p q t) := by
  classical
  obtain ⟨i, hi, hlt⟩ := not_dominated fp fq ne
  obtain ⟨j, hj, hgt⟩ := not_dominated fq fp ⟨i, hi, hlt.ne'⟩
  let L := s.filter (fun k => p k < q k)
  let R := s.filter (fun k => q k < p k)
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image L (vanishing p q)
    ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image R (vanishing p q)
    ⟨j, Finset.mem_filter.mpr ⟨hj, hgt⟩⟩
  obtain ⟨has, hal⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbs, hbr⟩ := Finset.mem_filter.mp hb
  have lt : vanishing p q a < vanishing p q b :=
    (low_pos (hp a has) hal).trans (high_pos (hp b hbs) hbr)
  have nn (t : ℝ) (ta : vanishing p q a ≤ t) (tb : t ≤ vanishing p q b) :
      ∀ k ∈ s, 0 ≤ lineAt p q t k := by
    intro k hk
    exact between_pos (hp k hk) (fun h => hmax k (Finset.mem_filter.mpr ⟨hk, h⟩))
      (fun h => hmin k (Finset.mem_filter.mpr ⟨hk, h⟩)) ta tb
  have cover : ∀ k ∈ s, lineAt p q (vanishing p q a) k ≠ 0 ∨
      lineAt p q (vanishing p q b) k ≠ 0 := by
    intro k hk
    by_contra! h
    have e := fixed lt.ne (h.1.trans h.2.symm)
    have h0 := h.1
    simp [lineAt, ← e, (hp k hk).ne'] at h0
  obtain ⟨bd, agree⟩ := shared_boundary he sh (line_fits fp fq _) (line_fits fp fq _)
    (nn _ le_rfl lt.le) (nn _ lt.le le_rfl)
    ⟨a, has, at_zero hal.ne⟩ ⟨b, hbs, at_zero hbr.ne'⟩ cover
  refine ⟨bd, fun t => ⟨?_, fun k hk nc _ => bd.2.2 k hk nc⟩⟩
  intro k hk c
  obtain ⟨ea, eb⟩ := agree k hk c
  have e := fixed lt.ne (ea.trans eb.symm)
  simpa [lineAt, ← e] using ea

/-- At the two outermost vanishing parameters every varying coefficient changes
    sign or vanishes. Uniqueness of each zero and the three orders then suffice. -/
theorem unique (he : Endpoints) (hs : Signed) (hc : Compare) :
    ∀ (d : ℕ) (s : Finset (Fin 2 →₀ ℕ)) (p q : (Fin 2 →₀ ℕ) → ℝ),
      (d : ℤ) = 2 * (s.card : ℤ) - 5 →
      (∀ i ∈ s, 0 < i 0 + i 1 ∧ i 0 + i 1 ≤ d) → (∃ i ∈ s, i 0 + i 1 = d) →
      (∀ i ∈ s, 0 < p i) →
      (∀ x y : ℝ, x + y = 1 → (∑ i ∈ s, p i * x^(i 0) * y^(i 1)) = 1) →
      (∀ x y : ℝ, x + y = 1 → (∑ i ∈ s, q i * x^(i 0) * y^(i 1)) = 1) →
      ∀ i ∈ s, p i = q i := by

  classical
  intro d s p q hd hb hh hp fp fq i hi
  by_contra hn
  have sh : Shape d s := ⟨hd, hb, hh⟩
  have hne : p i ≠ q i := hn
  obtain ⟨bd, trim⟩ := all_trimmed he sh fp fq hp ⟨i, hi, hne⟩
  let T := s.filter (fun j => p j ≠ q j)
  have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image T (vanishing p q) hT
  obtain ⟨b, hb', hmax⟩ := Finset.exists_max_image T (vanishing p q) hT
  obtain ⟨has, han⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbs, hbn⟩ := Finset.mem_filter.mp hb'
  have hab : a ≠ b := by
    obtain ⟨u, hu, hlu⟩ := not_dominated fp fq ⟨i, hi, hne⟩
    obtain ⟨v, hv, hlv⟩ := not_dominated fq fp ⟨i, hi, hne.symm⟩
    have low := (hmin u (Finset.mem_filter.mpr ⟨hu, hlu.ne⟩)).trans_lt (low_pos (hp u hu) hlu)
    have high := (high_pos (hp v hv) hlv).trans_le (hmax v (Finset.mem_filter.mpr ⟨hv, hlv.ne'⟩))
    exact fun e => (low.trans high).ne (congrArg (vanishing p q) e)
  have F := line_fits fp fq
  have ua := hs d s _ sh (F (vanishing p q a)) (trim _) bd.1 bd.2.1 bd.2.2 a has (at_zero han)
  have ub := hs d s _ sh (F (vanishing p q b)) (trim _) bd.1 bd.2.1 bd.2.2 b hbs (at_zero hbn)
  have cmp := hc d s _ _ sh (F (vanishing p q a)) (F (vanishing p q b))
    (trim _) (trim _) bd.1 bd.2.1 bd.2.2 ⟨a, has, at_zero han⟩ ⟨b, hbs, at_zero hbn⟩
  refine two_zeros sh (F _) (F _) has hbs hab (at_zero han) (at_zero hbn) ua ub ?_ cmp
  intro k hk hdiff
  have h : p k ≠ q k := fun heq => hdiff (by simp [lineAt, heq])
  have ht : k ∈ T := Finset.mem_filter.mpr ⟨hk, h⟩
  exact outside_neg h (hmin k ht) (hmax k ht)

end OMA.A143109

namespace OMA.A143109
open OMA.S_oeis_a143109

private theorem exponent_sum (i : Fin 2 →₀ ℕ) :
    (i.sum fun _ e => e) = i 0 + i 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private theorem degree_bound {p : Bivariate} {i : Fin 2 →₀ ℕ} (h : i ∈ p.support) :
    i 0 + i 1 ≤ p.totalDegree := by
  rw [← exponent_sum]
  exact MvPolynomial.le_totalDegree h

private theorem eval_expansion (p : Bivariate) (x y : ℝ) :
    MvPolynomial.eval ![x, y] p = ∑ i ∈ p.support, p.coeff i * x^(i 0) * y^(i 1) := by
  simp [MvPolynomial.eval_eq', Fin.prod_univ_two, mul_assoc]

/-- At fixed support, uniqueness of the normalized coefficient vector
    implies finiteness since the degree bounds each coordinate. -/
theorem finite_of_unique
    (uniq : ∀ (d : ℕ) (s : Finset (Fin 2 →₀ ℕ)) (p q : (Fin 2 →₀ ℕ) → ℝ),
      (d : ℤ) = 2 * (s.card : ℤ) - 5 →
      (∀ i ∈ s, 0 < i 0 + i 1 ∧ i 0 + i 1 ≤ d) →
      (∃ i ∈ s, i 0 + i 1 = d) →
      (∀ i ∈ s, 0 < p i) →
      (∀ x y : ℝ, x + y = 1 → (∑ i ∈ s, p i * x^(i 0) * y^(i 1)) = 1) →
      (∀ x y : ℝ, x + y = 1 → (∑ i ∈ s, q i * x^(i 0) * y^(i 1)) = 1) →
      ∀ i ∈ s, p i = q i) : type_of% @OMA.S_oeis_a143109.main := by
  classical
  intro n hn
  let R := Finset.range (2*n+1)
  let B : Finset (Fin 2 →₀ ℕ) := (R ×ˢ R).image fun t =>
    Finsupp.ofSupportFinite ![t.1, t.2] (Set.toFinite _)
  apply Set.Finite.of_injOn (f := fun p : Bivariate => p.support)
    (t := (B.powerset : Set (Finset (Fin 2 →₀ ℕ)))) _ _ (Finset.finite_toSet _)
  · rintro p ⟨_, _, _, hd, _⟩
    change p.support ∈ B.powerset
    apply Finset.mem_powerset.mpr
    intro i hi
    have := degree_bound hi
    refine Finset.mem_image.mpr ⟨(i 0, i 1), Finset.mem_product.mpr ⟨?_, ?_⟩,
      Finsupp.ofSupportFinite_fin_two_eq i⟩
    · exact Finset.mem_range.mpr (by dsimp; omega)
    · exact Finset.mem_range.mpr (by dsimp; omega)
  · rintro p ⟨hp, hz, hc, hd, he⟩ q ⟨_, _, _, _, hf⟩ (hs : p.support = q.support)
    apply MvPolynomial.ext
    intro i
    by_cases hi : i ∈ p.support
    · refine uniq p.totalDegree p.support p.coeff q.coeff (by rw [hc]; exact hd)
        ?_ ?_ ?_ ?_ ?_ i hi
      · intro j hj
        refine ⟨?_, degree_bound hj⟩
        by_contra! h
        have hj0 : j = 0 := by
          ext k
          fin_cases k
          · change j 0 = 0
            omega
          · change j 1 = 0
            omega
        exact MvPolynomial.mem_support_iff.mp hj (by rw [hj0, hz])
      · have hn' : p.support.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup p.support hn' (fun j => j.sum fun _ e => e)
        exact ⟨j, hj, (exponent_sum j).symm.trans hj'.symm⟩
      · intro j hj
        exact (hp j).lt_of_ne (MvPolynomial.mem_support_iff.mp hj).symm
      · intro x y h
        rw [← eval_expansion]
        exact he x y h
      · intro x y h
        rw [hs, ← eval_expansion]
        exact hf x y h
    · rw [MvPolynomial.notMem_support_iff.mp hi,
          MvPolynomial.notMem_support_iff.mp (by rwa [← hs])]

end OMA.A143109

end

open OMA.A143109 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143109.main := by
  exact finite_of_unique (unique (endpoints_of_sharp sharp) (signed_of_sharp sharp)
    (compare_of_sharp sharp))
