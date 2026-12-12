import Mathlib

/-!
# The logarithmic product integral as a shifted multiple zeta series

Source: https://mathoverflow.net/questions/262053
Credit: @MMexicann

The question asks for an evaluation in higher dimensions and for the connection
to multiple zeta functions. For positive integral n and m this is a shifted
Mordell–Tornheim series of depth m. Its indices start at zero, so that in the
usual positive-index convention the last denominator is shifted by 1-m.
Grouping the series by total degree yields a single series in unsigned Stirling
numbers of the first kind. The final assertion bounds the truncation error. In a
box of side N the error is at most Cₘ √(N+1)/(N+1)^n, uniformly for n ≥ 1.

Use the open unit cube to omit the null boundary where the logarithm or
the denominator of the original integrand may be undefined.
-/

open MeasureTheory Set

namespace OMA.S_mo_262053

def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Ioo 0 1)

noncomputable def integrand (m : ℕ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m

noncomputable def term (n : ℕ) {m : ℕ} (j : Fin m → ℕ) : ℝ :=
  (∏ i, 1 / ((j i : ℝ) + 1)) / ((∑ i, (j i : ℝ)) + 1)^n

def box (m N : ℕ) := Fintype.piFinset (fun _ : Fin m => Finset.range N)

theorem main : ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    IntegrableOn (integrand m) (cube n) ∧
    HasSum (fun j : Fin m → ℕ => term n j) (∫ x in cube n, integrand m x) ∧
    HasSum (fun r : ℕ => (m.factorial:ℝ) * ↑(Nat.stirlingFirst (r+m) m) /
      ((↑(r+m).factorial:ℝ) * ((r:ℝ)+1)^n)) (∫ x in cube n, integrand m x) ∧
    ∀ N : ℕ, |(∫ x in cube n, integrand m x) - ∑ j ∈ box m N, term n j| ≤
      C * Real.sqrt ((N:ℝ)+1) / ((N:ℝ)+1)^n := by
  sorry

end OMA.S_mo_262053
