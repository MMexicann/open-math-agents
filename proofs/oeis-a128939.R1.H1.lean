import OMAReductions.R_oeis_a128939_R1
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Tactic.SplitIfs

open OMA.S_oeis_a128939

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a128939.R1.H1.lean#L6-L27 (via LTS Wiki)
theorem OMA.solution : OMA.R_oeis_a128939_R1.H1 := by
  intro n _
  refine ⟨if n < 4 then List.replicate n 1
    else if n % 4 = 3 then 7 :: List.replicate (n / 4 - 1) 4
    else List.replicate (n / 4) 4 ++ List.replicate (n % 4) 1, ?_⟩
  unfold prediction
  split_ifs <;>
    simp [List.mem_replicate, List.sum_replicate, List.prod_replicate, nsmul_eq_mul,
      or_imp, forall_and] <;> omega
