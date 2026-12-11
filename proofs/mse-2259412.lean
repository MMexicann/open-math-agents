import OMAStatements.S_mse_2259412

-- Shorter proof by @MMexicann.
open Nat Finset Filter OMA.S_mse_2259412

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-2259412.lean#L18-L19 (via LTS Wiki)
lemma a_succ (n : ℕ) : a (n + 1) = a n + (n + 1).factorial := by
  simp [a, Finset.sum_Icc_succ_top]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-2259412.lean#L21-L29 (via LTS Wiki)
lemma a_diff (n d : ℕ) : ∃ V, a (n + 1 + d) = a n + (n + 1).factorial * (1 + (n + 2) * V) := by
  induction d with
  | zero => exact ⟨0, by simp [a_succ]⟩
  | succ d ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨W, hW⟩ := factorial_dvd_factorial (show n + 2 ≤ n + 1 + d + 1 by omega)
    refine ⟨V + W, ?_⟩
    rw [← add_assoc, a_succ, hV, hW, factorial_succ (n + 1)]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-2259412.lean#L31-L47 (via LTS Wiki)
lemma bound (p : ℕ) (hp : p.Prime) :
    ∀ᶠ n in atTop, p ∣ n + 2 → ¬ p ^ (n + 2) ∣ a n := by
  by_cases h : ∃ n, p ∣ n + 2 ∧ p ^ (n + 2) ∣ a n
  · obtain ⟨n,d,e⟩ := h
    refine eventually_atTop.2 ⟨n + 1, fun m l _ f => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨v,g⟩ := a_diff n k
    have H := (pow_dvd_pow p (by omega : n + 2 ≤ n + 1 + k + 2)).trans f
    rw [g, Nat.dvd_add_right e] at H
    have C : Coprime p (1 + (n + 2) * v) :=
      Coprime.of_dvd_left d (by simp [coprime_add_mul_left_right])
    have := (hp.pow_dvd_iff_le_factorization (factorial_ne_zero _)).mp
      ((C.pow_left _).dvd_of_dvd_mul_right H)
    have := (factorization_factorial_le_div_pred hp (n + 1)).trans (Nat.div_le_self ..)
    omega
  · exact Eventually.of_forall fun n d e => h ⟨n,d,e⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mse-2259412.lean#L49-L76 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mse_2259412.main := by
  intro h
  let P := h.toFinset
  let M := ∏ p ∈ P, p
  have pr {p} (hp : p ∈ P) : p.Prime := (h.mem_toFinset.mp hp).1
  have m : 0 < M := prod_pos fun p hp => (pr hp).pos
  have E : ∀ᶠ n in atTop, ∀ p ∈ P, p ∣ n + 2 → ¬ p ^ (n + 2) ∣ a n :=
    P.eventually_all.2 fun p hp => bound p (pr hp)
  obtain ⟨N,t⟩ := eventually_atTop.1 (E.and (eventually_pow_lt_factorial_sub M 1))
  have := Nat.le_mul_of_pos_right (N + 3) m
  have D := dvd_mul_left M (N + 3)
  generalize (N + 3) * M = z at *
  rcases z with _ | _ | n
  · omega
  · omega
  have L : factorial n ≤ a n := single_le_sum (f := factorial)
    (fun _ _ => Nat.zero_le _) (mem_Icc.2 ⟨by omega, le_rfl⟩)
  have T : M ^ (n + 1) < factorial n := by simpa using (t (n + 1) (by omega)).2
  apply (T.trans_le L).not_ge
  refine Nat.le_of_dvd (by positivity) ((dvd_iff_prime_pow_dvd_dvd ..).2 ?_)
  rintro p (_|k) hp hd
  · simp
  have r : p ∈ P := h.mem_toFinset.mpr ⟨hp,n,by omega,(dvd_pow_self p k.succ_ne_zero).trans hd⟩
  have s : p ∣ M := dvd_prod_of_mem id r
  apply pow_dvd_pow_of_dvd_of_le s
  by_contra f
  exact (t n (by omega)).1 p r (s.trans D) ((pow_dvd_pow p (by omega)).trans hd)
