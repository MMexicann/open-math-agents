import OMAStatements.S_mo_413703

-- Shorter proof by @MMexicann.
namespace OMA.P413703
open OMA.S_mo_413703

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L8-L12 (via LTS Wiki)
theorem prod_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∏ κ, f κ = ∏ κ : Fin m → Bool, (f (Fin.cons true κ) * f (Fin.cons false κ)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool,
    ← Finset.prod_mul_distrib]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L14-L14 (via LTS Wiki)
noncomputable def pw {m : ℕ} (x : Fin m → ℝ) (k : ℕ) : ℝ := ∑ i, (x i ^ 2)^k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L16-L18 (via LTS Wiki)
theorem pw_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (k : ℕ) :
    pw (x ∘ σ) k = pw x k :=
  Equiv.sum_comp σ (fun i => (x i ^ 2)^k)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L20-L28 (via LTS Wiki)
theorem pw_neg {m : ℕ} (x : Fin m → ℝ) (i : Fin m) (k : ℕ) :
    pw (Function.update x i (-x i)) k = pw x k := by
  unfold pw
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L30-L36 (via LTS Wiki)
theorem Q3 (x : Fin 3 → ℝ) : Q x = 2 * pw x 2 - pw x 1 ^ 2 := by
  have hx : x = ![x 0, x 1, x 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  simp [Q, pw, prod_succ, Fin.sum_univ_succ]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L38-L39 (via LTS Wiki)
theorem c2 (a b c : Bool) (f : Fin 0 → Bool) :
    (Fin.cons a (Fin.cons b (Fin.cons c f)) : Fin 3 → Bool) 2 = c := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L44-L54 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem Q4 (x : Fin 4 → ℝ) :
    Q x = (-5 / 3) * pw x 1 ^ 4 + 12 * pw x 1 ^ 2 * pw x 2 - (64 / 3) * pw x 1 * pw x 3 -
      4 * pw x 2 ^ 2 + 16 * pw x 4 := by
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  simp [Q, pw, prod_succ, Fin.sum_univ_succ, c2]
  ring

end OMA.P413703

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-413703.lean#L58-L65 (via LTS Wiki)
open OMA.P413703 in
theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  constructor <;> intro x <;> constructor <;> intro i <;> simp only [Q3, Q4, pw_perm, pw_neg]
