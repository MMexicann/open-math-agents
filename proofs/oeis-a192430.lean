import OMAStatements.S_oeis_a192430
import Mathlib

-- Original formalization by @ivillar.
open OMA.S_oeis_a192430

private def cd : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (1, 1)
  | n + 2 => (2 * (cd (n + 1)).2 + (cd n).1,
      2 * ((cd (n + 1)).1 + (cd (n + 1)).2) + (cd n).2)

section
open Polynomial

private noncomputable def q (n : ℕ) : ℤ[X] := C (cd n).2 * X + C (cd n).1

private theorem dvd_step : ∀ n, (X^2 - X - 1 : ℤ[X]) ∣ p n - q n
  | 0 => by simp [p, q, cd]
  | 1 => by simp [p, q, cd]
  | n + 2 => by
    obtain ⟨u, hu⟩ := dvd_step (n + 1)
    obtain ⟨v, hv⟩ := dvd_step n
    refine ⟨2 * X * u + v + C (2 * (cd (n + 1)).2) - p n, ?_⟩
    simp only [p, q, cd, map_add, map_mul, map_ofNat] at *
    linear_combination 2 * X * hu + hv

private theorem a_eq (n : ℕ) : a n = (cd n).1 := by
  have hm : (X^2 - X - 1 : ℤ[X]).Monic := by monicity!
  have hd : (X^2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!
  unfold a reduce
  rw [modByMonic_eq_of_dvd_sub hm (dvd_step n), (modByMonic_eq_self_iff hm).mpr]
  · simp [q]
  · exact hd ▸ degree_linear_lt
end

private theorem rc (n : ℕ) : (cd (n + 2)).1 = 2 * (cd (n + 1)).2 + (cd n).1 := rfl
private theorem rd (n : ℕ) : (cd (n + 2)).2 = 2 * ((cd (n + 1)).1 + (cd (n + 1)).2) + (cd n).2 := rfl

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a192430.main := by
  have r (n : ℕ) : (cd (n + 4)).1 = 2*(cd (n + 3)).1 + 6*(cd (n + 2)).1 -
      2*(cd (n + 1)).1 - (cd n).1 := by
    linear_combination rc (n + 2) + 2 * rd (n + 1) - 2 * rc (n + 1) - rc n
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [a_eq] using r j
  simp_rw [a_eq]
  rw [G, eq_mul_inv_iff_mul_eq (by simp)]
  let F := mk (fun n => ((cd n).1 : ℚ))
  have h : F - 2*(X^1*F) - 6*(X^2*F) + 2*(X^3*F) + X^4*F = -(X^3+5*X^2+X-1) := by
    ext n
    simp only [F, map_add, map_sub, map_neg, ← map_ofNat (C : ℚ →+* PowerSeries ℚ),
      coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one]
    rcases lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num [cd]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have b := congrArg (Int.cast : ℤ → ℚ) (r j)
    push_cast at b
    simp
    linear_combination b
  convert h using 1
  ring
