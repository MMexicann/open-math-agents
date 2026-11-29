import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Count cyclic subgroups of A₅ through their underlying sets, obtained by enumerating
powers below each permutation's order, computed from its cycle type. The original finite
certificate (cyclic subgroups as sets of powers) is credited to @ldy985. -/

open Finset Subgroup Set

abbrev OMA.A := alternatingGroup (Fin 5)

def OMA.P (g : A) := (range g.val.cycleType.lcm).image (g ^ ·)

theorem OMA.C : (Finset.univ.image P).card = 32 := by decide +kernel

theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  have hz (g : A) : (zpowers g : Set A) = P g := by
    rw [P, Equiv.Perm.lcm_cycleType, orderOf_coe, image_range_orderOf, Set.coe_toFinset]
  change Set.ncard {H : Subgroup A | _} = _
  rw [← ncard_image_of_injective _ SetLike.coe_injective, ← C, ← ncard_coe_finset,
    ← ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext
  simp [Subgroup.isCyclic_iff_exists_zpowers_eq_top, ← hz]
