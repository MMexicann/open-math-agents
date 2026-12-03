import OMAReductions.R_oeis_a000166_R1_H2_R3
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- The first proof of this step was merged in PR #173190.

namespace OMA.DerangementCongruence

def signed : ℕ → ℤ
  | 0 => 1
  | n + 1 => 1 - ((n : ℤ) + 1) * signed n

lemma derangements_eq (n : ℕ) :
    (numDerangements n : ℤ) = (-1) ^ n * signed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numDerangements_succ, ih, signed, pow_succ]
    ring

lemma shift_eq {d m : ℕ} (hm : d ∣ m) (r : ℕ) :
    (signed (m + r) : ZMod d) = (signed r : ZMod d) := by
  have hz := (ZMod.natCast_eq_zero_iff m d).2 hm
  induction r with
  | zero =>
    cases m <;> simp_all [signed]
  | succ r ih =>
    simp [signed, ih, hz]

end OMA.DerangementCongruence

open OMA.DerangementCongruence

theorem OMA.solution : OMA.R_oeis_a000166_R1_H2_R3.H2 := by
  intro n a _ hn ha r hr hnr d hd
  have hs := shift_eq hd r
  rw [Nat.sub_add_cancel (by omega : r ≤ n)] at hs
  have he := derangements_eq n
  have ho := derangements_eq r
  rw [hn.neg_one_pow, one_mul, ha, Nat.cast_pow] at he
  rw [hr.neg_one_pow, neg_one_mul] at ho
  have hj := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).1 hs.symm)
  rw [ho, neg_neg, hj, ← he, jacobiSym.pow_left]
  nlinarith [sq_nonneg (jacobiSym (a : ℤ) d)]
