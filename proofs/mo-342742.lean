import OMAStatements.S_mo_342742
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# An elementary solution under the question's own Schanuel hypothesis

Credit: @MMexicann
Source: https://mathoverflow.net/questions/342742

Use the identity and the principal logarithm at z = log(-1). The real part
of log z is positive while z is purely imaginary and nonzero. Schanuel gives
algebraic independence of z, log z. Their exponentials are -1 and z.
The relation X₁ + X₂ (Y₁ + 1) - Y₂ = 0 involves all four variables.
-/

namespace OMA.Will

theorem logs_independent :
    LinearIndependent ℚ ![Complex.log (-1), Complex.log (Complex.log (-1))] := by
  have hr : 0 < (Complex.log (Complex.log (-1))).re := by
    rw [Complex.log_re, Complex.log_neg_one, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg Real.pi_pos.le]
    exact Real.log_pos (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
  have hn : Complex.log (-1) ≠ 0 := by
    rw [Complex.log_neg_one]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  rw [linearIndependent_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    exact hr.ne' (congrArg Complex.re h)
  · intro a ha
    have h := congrArg Complex.re ha
    rw [Complex.smul_re, show (Complex.log (-1)).re = 0 by simp [Complex.log_neg_one]] at h
    have az : a = 0 := (smul_eq_zero.mp h).resolve_right hr.ne'
    rw [az, zero_smul] at ha
    exact hn ha.symm

theorem logs_nonzero (i : Fin 2) :
    (![Complex.log (-1), Complex.log (Complex.log (-1))] : Fin 2 → ℂ) i ≠ 0 :=
  logs_independent.ne_zero i

theorem logs_exp : Complex.exp ∘ ![Complex.log (-1), Complex.log (Complex.log (-1))] =
    ![-1, Complex.log (-1)] := by
  funext i
  fin_cases i
  · exact Complex.exp_log (neg_ne_zero.mpr one_ne_zero)
  · exact Complex.exp_log (logs_nonzero 0)

end OMA.Will

namespace OMA.Will

/-- An independent subfamily of the original length cannot use an algebraic
entry or select any original value twice. -/
theorem extract_aux {ι : Type} [Finite ι] (x y : ι → ℂ)
    (hy : ∀ i, y i = -1 ∨ ∃ j, y i = x j)
    (hs : ∃ σ : ι → (ι ⊕ ι), AlgebraicIndependent ℚ ((Sum.elim x y) ∘ σ)) :
    AlgebraicIndependent ℚ x := by
  obtain ⟨σ, h⟩ := hs
  have hn : IsAlgebraic ℚ (-1 : ℂ) := by
    simpa using (isAlgebraic_algebraMap (A := ℂ) (-1 : ℚ))
  have lift (i : ι) : ∃ j, (Sum.elim x y ∘ σ) i = x j := by
    have ht := h.transcendental i
    simp only [Function.comp_apply] at ht ⊢
    cases he : σ i with
    | inl j => exact ⟨j, rfl⟩
    | inr j =>
      rcases hy j with hj | hj
      · rw [he, Sum.elim_inr, hj] at ht
        exact (ht hn).elim
      · exact hj
  choose τ hτ using lift
  have hi : Function.Injective τ := by
    intro i j hij
    apply h.injective
    rw [hτ, hτ, hij]
  let e : ι ≃ ι := Equiv.ofBijective τ ⟨hi, Finite.surjective_of_injective hi⟩
  have heq : (Sum.elim x y ∘ σ) ∘ e.symm = x := by
    funext j
    exact (hτ (e.symm j)).trans (congrArg x (e.apply_symm_apply j))
  exact heq ▸ h.comp e.symm e.symm.injective

theorem extract (z w : ℂ)
    (hs : ∃ σ : Fin 2 → (Fin 2 ⊕ Fin 2),
      AlgebraicIndependent ℚ ((Sum.elim ![z,w] ![-1,z]) ∘ σ)) :
    AlgebraicIndependent ℚ ![z,w] := by
  refine extract_aux ![z,w] ![-1,z] ?_ hs
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩

end OMA.Will

namespace OMA.Will

open MvPolynomial

noncomputable def witness (K : Type) [Field K] : MvPolynomial (Fin 2 ⊕ Fin 2) K :=
  X (Sum.inl 0) + X (Sum.inl 1) * (X (Sum.inr 0) + 1) - X (Sum.inr 1)

theorem middle_vars (K : Type) [Field K] :
    (X (Sum.inl 1) * (X (Sum.inr 0) + 1) : MvPolynomial (Fin 2 ⊕ Fin 2) K).vars =
      {Sum.inl 1} ∪ {Sum.inr 0} := by
  have hn : (X (Sum.inr 0) + 1 : MvPolynomial (Fin 2 ⊕ Fin 2) K) ≠ 0 := by
    intro h
    simpa using congrArg (fun p : MvPolynomial (Fin 2 ⊕ Fin 2) K => constantCoeff p) h
  have hv : (X (Sum.inr 0) + 1 : MvPolynomial (Fin 2 ⊕ Fin 2) K).vars = {Sum.inr 0} := by
    rw [vars_add_of_disjoint (by simp)]
    simp
  rw [vars_def, degrees_mul_eq (X_ne_zero _) hn, Multiset.toFinset_add, ← vars_def,
    ← vars_def, vars_X, hv]

theorem witness_irred (K : Type) [Field K] : Irreducible (witness K) := by
  have h := irreducible_mul_X_add (1 : MvPolynomial (Fin 2 ⊕ Fin 2) K)
    (X (Sum.inl 1) * (X (Sum.inr 0) + 1) - X (Sum.inr 1)) (Sum.inl 0)
    one_ne_zero (by simp) (by
      rw [sub_eq_add_neg, vars_add_of_disjoint (by rw [middle_vars, vars_neg, vars_X]; decide),
        middle_vars, vars_neg, vars_X]
      decide) isRelPrime_one_left
  simpa only [one_mul, ← add_sub_assoc, witness] using h

theorem witness_vars (K : Type) [Field K] : (witness K).vars = Finset.univ := by
  have hv : (X (Sum.inl 0) + X (Sum.inl 1) * (X (Sum.inr 0) + 1) :
      MvPolynomial (Fin 2 ⊕ Fin 2) K).vars =
      {Sum.inl 0} ∪ ({Sum.inl 1} ∪ {Sum.inr 0}) := by
    rw [vars_add_of_disjoint (by rw [vars_X, middle_vars]; decide), vars_X, middle_vars]
  unfold witness
  rw [sub_eq_add_neg, vars_add_of_disjoint (by rw [hv, vars_neg, vars_X]; decide),
    hv, vars_neg, vars_X]
  decide

theorem witness_eval {K : Type} [Field K] (f : K →+* ℂ) (z w : ℂ) :
    MvPolynomial.eval₂ f (Sum.elim ![z, w] ![-1, z]) (witness K) = 0 := by
  simp [witness, eval₂_sub]

end OMA.Will

namespace OMA.Will

theorem dependent {ι : Type} (x : ι → ℂ) (P : MvPolynomial ι ↥(algebraicClosure ℚ ℂ))
    (hp : P ≠ 0) (h : P.eval₂ (algebraMap ↥(algebraicClosure ℚ ℂ) ℂ) x = 0) :
    ¬ AlgebraicIndependent ℚ x :=
  fun hx => hp (hx.algebraicClosure.eq_zero_of_aeval_eq_zero P h)

end OMA.Will

namespace OMA.Will

theorem exchange {α z : ℂ} (ha : IsAlgebraic (IntermediateField.adjoin ℚ {z}) α)
    (ht : Transcendental ℚ α) : IsAlgebraic (IntermediateField.adjoin ℚ {α}) z := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at ha ⊢
  by_contra hz
  let f : Unit → ℂ := fun _ => α
  have hf : AlgebraicIndependent ℚ f :=
    (algebraicIndependent_singleton_iff ()).mpr ht
  have hp := (hf.option_iff_transcendental z).mpr (by
    rw [show Set.range f = {α} from Set.range_const]
    exact hz)
  have he := hp.transcendental_adjoin (i := some ()) (s := {none}) (by simp)
  rw [Set.image_singleton] at he
  exact he ha

theorem at_most_one {n : ℕ} {x : Fin n → ℂ} {z : ℂ}
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {z}) (x i))
    (hi : AlgebraicIndependent ℚ x) : n ≤ 1 := by
  by_contra hn
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hz := exchange (ha i) (hi.transcendental i)
  rw [IntermediateField.isAlgebraic_adjoin_iff] at hz
  have he := hi.transcendental_adjoin (i := j) (s := {i}) (by simp [i, j])
  rw [Set.image_singleton] at he
  apply he
  refine (IntermediateField.isAlgebraic_adjoin_iff.mp (ha j)).adjoin_of_forall_isAlgebraic ?_
  intro y hy
  have hyz : y = z := hy.1
  exact hyz.symm ▸ hz

/-- Eliminate algebraic auxiliaries from a dependence relation. -/
theorem eliminate {n : ℕ} {x y : Fin n → ℂ} {z : ℂ}
    (hx : AlgebraicIndependent ℚ x)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {z}) (x i))
    (hxy : ¬ AlgebraicIndependent ℚ (Sum.elim x y)) :
    ¬ AlgebraicIndependent ℚ (fun i : Option (Fin n) => i.elim z y) := by
  intro hzy
  have hy : AlgebraicIndependent (IntermediateField.adjoin ℚ {z}) y := by
    rw [IntermediateField.algebraicIndependent_adjoin_iff]
    have h := ((AlgebraicIndependent.iff_adjoin_image {none}).mp hzy).2
    rw [Set.image_singleton] at h
    let e : Fin n → ↥({none}ᶜ : Set (Option (Fin n))) := fun i => ⟨some i, by simp⟩
    have he : Function.Injective e := fun _ _ h' => Option.some.inj (congrArg Subtype.val h')
    exact h.comp e he
  let K := algebraicClosure (IntermediateField.adjoin ℚ {z}) ℂ
  have hxK : Set.range x ⊆ Set.range (algebraMap K ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨x i, mem_algebraicClosure_iff.mpr (ha i)⟩, rfl⟩
  have h := hx.sumElim_of_tower hxK hy.algebraicClosure
  apply hxy
  have eq : Sum.elim y x ∘ Equiv.sumComm (Fin n) (Fin n) = Sum.elim x y := by
    funext i
    cases i <;> rfl
  exact (algebraicIndependent_equiv' _ eq).mpr h

end OMA.Will

namespace OMA.Will

open OMA.S_mo_342742

/-- Elimination for question 4. If the x coordinates are algebraic over ℚ(z),
then an algebraic relation on x, y gives a nonzero polynomial relation on z, y.
One can take y to consist of the exponential coordinates, or any other block.
This is elimination at the given point. It need not preserve the converse. -/
theorem algebraic_inputs {n : ℕ} (z : ℂ) (x y : Fin n → ℂ)
    (hx : AlgebraicIndependent ℚ x)
    (ha : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ {z}) (x i))
    (P : MvPolynomial (Fin n ⊕ Fin n) Qalg) (hp : P ≠ 0)
    (h : P.eval₂ (algebraMap Qalg ℂ) (Sum.elim x y) = 0) :
    n ≤ 1 ∧ ∃ Q : MvPolynomial (Option (Fin n)) ℚ, Q ≠ 0 ∧
      MvPolynomial.aeval (fun i : Option (Fin n) => i.elim z y) Q = 0 := by
  refine ⟨at_most_one ha hx, ?_⟩
  have hn := eliminate hx ha (dependent _ P hp h)
  rw [algebraicIndependent_iff] at hn
  obtain ⟨Q, hbad⟩ := not_forall.mp hn
  obtain ⟨hQ, hne⟩ := not_imp.mp hbad
  exact ⟨Q, hne, hQ⟩

end OMA.Will

namespace OMA.Will

open OMA.S_mo_342742

/-- Write z = log(-1) and w = log z. The four generators in Schanuel's
conjecture are z, w, -1, z, so the two independent ones must be z and w. -/
theorem logs_algebraicIndependent (sc : Schanuel) :
    AlgebraicIndependent ℚ ![Complex.log (-1), Complex.log (Complex.log (-1))] := by
  have h := sc 2 _ logs_independent
  rw [logs_exp] at h
  exact extract _ _ h

theorem mem_elementary : Complex.log (-1) ∈ elementaryNumbers := by
  intro K hK
  exact hK.2 _ (K.neg_mem K.one_mem) (neg_ne_zero.mpr one_ne_zero)

theorem mem_liouvillian : Complex.log (-1) ∈ liouvillianNumbers := by
  intro K _ hK
  exact mem_elementary K hK

/-- The same data answer the mixed-logarithm question with one input in
each block. Both functions before applying the indicated log or exp are
the identity. The two blocks are (z, log z) and (exp z, z). -/
theorem mixed (sc : Schanuel) :
    ∃ (z : ℂ) (P : MvPolynomial (Fin 2 ⊕ Fin 2) Qalg),
      z ∈ elementaryNumbers ∧ z ∈ liouvillianNumbers ∧ z ≠ 0 ∧ Complex.log z ≠ 0 ∧
      AlgebraicIndependent ℚ ![z, Complex.log z] ∧ Irreducible P ∧ P.vars = Finset.univ ∧
      P.eval₂ (algebraMap Qalg ℂ) (Sum.elim ![z, Complex.log z] ![Complex.exp z, z]) = 0 := by
  refine ⟨Complex.log (-1), witness Qalg, mem_elementary, mem_liouvillian, logs_nonzero 0,
    logs_nonzero 1, logs_algebraicIndependent sc, witness_irred _, witness_vars _, ?_⟩
  rw [Complex.exp_log (neg_ne_zero.mpr one_ne_zero)]
  exact witness_eval _ _ _

/-- At the same point take the two elementary functions id and log.
Irreducibility holds even over the complex numbers, and no variable is absent. -/
theorem counterexample (sc : Schanuel) {S : Set ℂ} (hz : Complex.log (-1) ∈ S) :
    ¬ Excludes S := by
  intro hex
  let z : ℂ := Complex.log (-1)
  let F : Fin 2 → ℂ → ℂ := ![id, Complex.log]
  have hF (i : Fin 2) : ElementaryAt z (F i) := by
    fin_cases i
    · exact ElementaryAt.var
    · exact ElementaryAt.log ElementaryAt.var (logs_nonzero 0)
  have he : (fun i => F i z) = ![z, Complex.log z] := by
    funext i
    fin_cases i <;> rfl
  have h := hex 2 (by decide) (witness Qalg) (witness_irred Qalg).ne_zero
    (witness_irred Qalg) F z hF
  have hExp : (fun i => Complex.exp (F i z)) = ![-1, z] := by
    change Complex.exp ∘ (fun i => F i z) = _
    rw [he]
    exact logs_exp
  refine h ?_ ?_ ?_ hz
  · have hne : ∀ i, (![z, Complex.log z] : Fin 2 → ℂ) i ≠ 0 := logs_nonzero
    rw [← he] at hne
    exact hne
  · rw [he]
    exact logs_algebraicIndependent sc
  · rw [hExp, he]
    exact witness_eval _ _ _

end OMA.Will

theorem OMA.solution : type_of% @OMA.S_mo_342742.main := by
  intro sc
  exact ⟨OMA.Will.counterexample sc OMA.Will.mem_liouvillian,
    OMA.Will.counterexample sc OMA.Will.mem_elementary⟩
