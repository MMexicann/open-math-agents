import FormalConjectures.Arxiv.«2604.08040».Conjecture5_5
import Mathlib

/-! We use @ldy985's method of counting cyclic subgroups by their carriers. Enumerate those carriers as
the sets of powers of even permutations, using each permutation's cycle type to find its order. -/

open Set
theorem OMA.solution : type_of% @Arxiv.«2604.08040».cyc_alternatingGroup_five := by
  let f (g : alternatingGroup (Fin 5)) := (Finset.range g.1.cycleType.lcm).image (g ^ ·)
  have h : (Finset.univ.image f).card = 32 := by decide +kernel
  change ncard {H : Subgroup _ | _} = _
  rw [← ncard_image_of_injective _ SetLike.coe_injective, ← h, ← ncard_coe_finset,
    ← ncard_image_of_injective _ Finset.coe_injective]
  apply congrArg ncard
  ext
  simp [f, image_range_orderOf, Subgroup.isCyclic_iff_exists_zpowers_eq_top]
