import OMAStatements.S_oeis_a045798

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045798.lean#L3-L21 (via LTS Wiki)
-- Shifting by twenty adds four terms to the count without changing the predicate.
open OMA.S_oeis_a045798 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045798.main := by
  let : DecidablePred oddish := fun k => inferInstanceAs (Decidable (_ ∧ _))
  have p (x i : ℕ) : oddish (x + 2 * i * 10) ↔ oddish x := by
    unfold oddish
    rw [Nat.coprime_add_mul_right_left]
    exact and_congr_right' (by omega)
  have hi : (Set.ofPred oddish).Infinite :=
    Set.infinite_of_forall_exists_gt fun n => ⟨_, (p 11 n).2 (by decide), by omega⟩
  let f := Nat.nth oddish
  have K (m : ℕ) : f (m + 4) = f m + 20 := by
    have e := Nat.nth_count ((p _ 1).2 (Nat.nth_mem_of_infinite hi m))
    simp only [Nat.count_add', p, Nat.count_nth_of_infinite hi] at e
    exact e
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (f (m + 1 + 4) : ℤ) = f (m + 4) + f (m + 1) - f m
  rw [K, K]
  omega
