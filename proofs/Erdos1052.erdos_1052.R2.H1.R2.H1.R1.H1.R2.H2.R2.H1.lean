import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H1 := by
  intro p q _ hp _ horder _ _
  have hunit : IsUnit (q : ZMod (p ^ 2)) := (orderOf_ne_zero_iff.mp horder).isUnit
  have hcoprime : Nat.Coprime q (p ^ 2) := (ZMod.isUnit_iff_coprime q (p ^ 2)).mp hunit
  refine ⟨(Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) q p).mp hcoprime, ?_⟩
  obtain ⟨u, hu⟩ := hunit
  rw [← hu, orderOf_units]
  have htotient : (p ^ 2).totient = p * (p - 1) := by
    simpa only [pow_one] using Nat.totient_prime_pow_succ hp 1
  simpa only [htotient] using orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)
