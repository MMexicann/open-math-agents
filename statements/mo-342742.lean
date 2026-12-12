import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Solvability of equations of one unknown in elementary terms

Source: https://mathoverflow.net/questions/342742 (Jürgen Will, Conjecture, parts a and b)
Credit: @MMexicann

We answer the posted conjecture negatively under its own standing hypothesis,
Schanuel's conjecture. The negations below concern the two exclusion claims
*under* that hypothesis. Neither the truth nor the falsity of Schanuel is asserted.

For E we use the exp-log field of T. Chow, What is a closed-form number?
(1999), section 2. For L we use the algebraically closed version, as in the
linked definition of Liouvillian numbers. The counterexample belongs to both
fields using just the principal logarithm of a rational number.
-/

namespace OMA.S_mo_342742

open scoped Topology

/-- The finite-subfamily formulation of Schanuel's conjecture. Among the 2n
generators one can select n algebraically independent elements. -/
def Schanuel : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), LinearIndependent ℚ x →
    ∃ σ : Fin n → (Fin n ⊕ Fin n),
      AlgebraicIndependent ℚ ((Sum.elim x (Complex.exp ∘ x)) ∘ σ)

def ClosedEL (K : Subfield ℂ) : Prop :=
  (∀ a ∈ K, Complex.exp a ∈ K) ∧ (∀ a ∈ K, a ≠ 0 → Complex.log a ∈ K)

def elementaryNumbers : Set ℂ := {z | ∀ K : Subfield ℂ, ClosedEL K → z ∈ K}

def liouvillianNumbers : Set ℂ :=
  {z | ∀ K : Subfield ℂ, IsAlgClosed K → ClosedEL K → z ∈ K}

/-- Finite elementary expressions defined at z, with a choice of branch for
algebraic operations. Functions represent their local values near z. A root
step uses a polynomial whose specialization at z is nonzero. -/
inductive ElementaryAt (z : ℂ) : (ℂ → ℂ) → Prop where
  | var : ElementaryAt z id
  | const (a : ℂ) : ElementaryAt z (fun _ => a)
  | add {f g} : ElementaryAt z f → ElementaryAt z g → ElementaryAt z (fun t => f t + g t)
  | mul {f g} : ElementaryAt z f → ElementaryAt z g → ElementaryAt z (fun t => f t * g t)
  | inv {f} : ElementaryAt z f → f z ≠ 0 → ElementaryAt z (fun t => (f t)⁻¹)
  | exp {f} : ElementaryAt z f → ElementaryAt z (Complex.exp ∘ f)
  | log {f} : ElementaryAt z f → f z ≠ 0 → ElementaryAt z (Complex.log ∘ f)
  | root {d : ℕ} {a : Fin (d + 1) → ℂ → ℂ} {f : ℂ → ℂ} :
      (∀ i, ElementaryAt z (a i)) → (∃ i, a i z ≠ 0) →
      (∀ᶠ t in 𝓝 z, (∑ i, a i t * f t ^ i.val) = 0) → ElementaryAt z f

/-- The algebraic numbers inside the complex numbers. -/
abbrev Qalg := ↥(algebraicClosure ℚ ℂ)

/-- The two blocks of variables are the elementary values and their exponentials.
The source says that z must lie outside S, for S = L and for S = E. -/
def Excludes (S : Set ℂ) : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (P : MvPolynomial (Fin n ⊕ Fin n) Qalg), P ≠ 0 → Irreducible P →
    ∀ (E : Fin n → ℂ → ℂ) (z : ℂ), (∀ i, ElementaryAt z (E i)) →
      (∀ i, E i z ≠ 0) → AlgebraicIndependent ℚ (fun i => E i z) →
      P.eval₂ (algebraMap Qalg ℂ) (Sum.elim (fun i => E i z) (fun i => Complex.exp (E i z))) = 0 →
      z ∉ S

theorem main : Schanuel → (¬ Excludes liouvillianNumbers ∧ ¬ Excludes elementaryNumbers) := by
  sorry

end OMA.S_mo_342742
