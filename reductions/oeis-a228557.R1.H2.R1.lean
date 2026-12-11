import OMAReductions.R_oeis_a228557_R1

/-!
# An interval condition and a cancellation problem for A228557

Reduction by @MMexicann of the shifted matrix in @sturdy4days's reduction.
For a zero-one Hankel support, every initial square has a supported
involution precisely when the support meets every [m, 2m). The last
column proves necessity. For sufficiency, a single supported antidiagonal
pairs off a final interval, leaving an initial square of smaller order.

The second question is combinatorial. Given a symmetric matching,
can even and odd supported permutations still be paired up? This does
happen at small sizes, for example m = 4, so the cutoff matters.
Neither hypothesis below is claimed here.
-/

namespace OMA.R_oeis_a228557_R1_H2_R1

open Equiv Finset

/-- A Bertrand-type assertion about twin primes in one residue class. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ j, m ≤ j ∧ j < 2*m ∧ (6*j+5).Prime ∧ (6*j+7).Prime

/-- Eventual absence of a pairing between the two parities of matchings
whenever the board admits an involutive matching. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M,
    let ok (σ : Perm (Fin m)) := ∀ i,
      let j := (σ i).val + i.val + 1
      (6*j+5).Prime ∧ (6*j+7).Prime
    (∃ σ : Perm (Fin m), Function.Involutive σ ∧ ok σ) →
    ¬ Nonempty ({σ // ok σ ∧ Perm.sign σ = 1} ≃ {σ // ok σ ∧ Perm.sign σ = -1})

theorem reflect_matching (u : ℕ → Prop)
    (h : ∀ m : ℕ, 0 < m → ∃ j, m ≤ j ∧ j < 2*m ∧ u j) (m : ℕ) :
    ∃ σ : Equiv.Perm (Fin m), Function.Involutive σ ∧ ∀ i, u ((σ i).val + i.val + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨Equiv.refl _, fun _ => rfl, fun i => Fin.elim0 i⟩
    obtain ⟨j, hj, hj', hu⟩ := h m (by omega)
    let k := j - m
    have hsum : k + m = j := Nat.sub_add_cancel hj
    have hk : k < m := by omega
    obtain ⟨τ, hτ, ht⟩ := ih k hk
    -- Keep the matching below k, and reflect the interval [k,m) in itself.
    let f (i : Fin m) : Fin m :=
      if hi : i.val < k then
        ⟨(τ ⟨i.val, hi⟩).val, lt_trans (Fin.isLt _) hk⟩
      else
        ⟨j - 1 - i.val, by omega⟩
    have left (i : Fin m) (hi : i.val < k) :
        (f i).val = (τ ⟨i.val, hi⟩).val := by simp [f, hi]
    have right (i : Fin m) (hi : ¬ i.val < k) :
        (f i).val = j - 1 - i.val := by simp [f, hi]
    have hf : Function.Involutive f := by
      intro i
      apply Fin.ext
      by_cases hi : i.val < k
      · have hi' : (f i).val < k := by rw [left i hi]; exact Fin.isLt _
        have he : (⟨(f i).val, hi'⟩ : Fin k) = τ ⟨i.val, hi⟩ := Fin.ext (left i hi)
        rw [left (f i) hi', he, hτ ⟨i.val, hi⟩]
      · have hi' : ¬ (f i).val < k := by rw [right i hi]; omega
        rw [right (f i) hi', right i hi]
        omega
    refine ⟨⟨f, f, hf, hf⟩, hf, ?_⟩
    intro i
    change u ((f i).val + i.val + 1)
    by_cases hi : i.val < k
    · rw [left i hi]
      exact ht ⟨i.val, hi⟩
    · rw [right i hi, show j - 1 - i.val + i.val + 1 = j by omega]
      exact hu

theorem matching_iff (u : ℕ → Prop) :
    (∀ m : ℕ, ∃ σ : Perm (Fin m), Function.Involutive σ ∧
        ∀ i, u ((σ i).val + i.val + 1)) ↔
    (∀ m : ℕ, 0 < m → ∃ j, m ≤ j ∧ j < 2*m ∧ u j) := by
  refine ⟨?_, reflect_matching u⟩
  intro h m hm
  obtain ⟨σ, _, hs⟩ := h m
  let i : Fin m := ⟨m-1, by omega⟩
  have hi : i.val = m-1 := rfl
  exact ⟨(σ i).val + i.val + 1, by omega, by omega, hs i⟩

theorem signed_matchings (m : ℕ) (u : ℕ → Prop) [DecidablePred u] :
    let ok (σ : Perm (Fin m)) := ∀ i, u ((σ i).val + i.val + 1)
    (Matrix.of (fun i j : Fin m => if u (i.val+j.val+1) then (1:ℤ) else 0)).det =
      ((univ.filter fun σ => ok σ ∧ Perm.sign σ = 1).card : ℤ) -
      ((univ.filter fun σ => ok σ ∧ Perm.sign σ = -1).card : ℤ) := by
  intro ok
  rw [Matrix.det_apply]
  have count (p : Perm (Fin m) → Prop) [DecidablePred p] :
      ((univ.filter p).card : ℤ) = ∑ σ, if p σ then (1:ℤ) else 0 := by
    rw [← sum_filter]
    simp
  rw [count, count, ← sum_sub_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply]
  by_cases hs : ok σ
  · have all : ∀ i, u ((σ i).val + i.val + 1) := hs
    rcases Int.units_eq_one_or (Perm.sign σ) with e | e <;> simp [hs, all, e]
  · have no : ¬ ∀ i, u ((σ i).val + i.val + 1) := hs
    obtain ⟨i, hi⟩ := not_forall.mp no
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]
    simp [hs]

theorem main : H1 → H2 → OMA.R_oeis_a228557_R1.H2 := by
  rintro h ⟨M, hM⟩
  refine ⟨M, fun m hm => ?_⟩
  let u (j : ℕ) := (6*j+5).Prime ∧ (6*j+7).Prime
  have hno := hM m hm (reflect_matching u h m)
  intro hz
  apply hno
  apply Fintype.card_eq.mp
  rw [Fintype.card_subtype, Fintype.card_subtype]
  have hzero := (signed_matchings m u).symm.trans hz
  exact Int.ofNat_inj.mp (sub_eq_zero.mp hzero)

end OMA.R_oeis_a228557_R1_H2_R1
