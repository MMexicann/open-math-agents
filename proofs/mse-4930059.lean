import OMAStatements.S_mse_4930059

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-4930059.lean#L3-L24 (via LTS Wiki)
open Nat ZMod in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4930059.main) := by
  rintro ⟨p,P,R⟩
  have B : ∀ n, n + 2 ≤ p n := Nat.rec (P 0).two_le fun k _ => by have := R k; grind
  have := Fact.mk (P 2)
  have := B 2
  obtain ⟨c,t⟩ : ∃ c : ℤ, ↑(p 2) = 3 * c + 1 ∨ ↑(p 2) = 3 * c - 1 :=
    ⟨((p 2 + 1) / 3 : ℕ), by have := (P 2).eq_one_or_self_of_dvd 3; omega⟩
  have K : ∀ j, (p (j + 2) : ℤ) = 3 * c * 2 ^ j - 3 * c + p 2 :=
    Nat.rec (by simp) fun k _ => by
      have := (P (k + 3)).eq_one_or_self_of_dvd 3
      have := B (k + 2)
      have := R (k + 2)
      rw [succ_eq_add_one]
      ring_nf at *
      omega
  have := B (p 2 - 1 + 2)
  have := (dvd_prime (P (p 2 - 1 + 2))).1 <| (natCast_eq_zero_iff _ (p 2)).1 <| by
    rw [← Int.cast_natCast, K]
    simp [pow_card_sub_one_eq_one (p := p 2) (Ring.two_ne_zero (by rw [ringChar_zmod_n]; omega))]
  omega
