import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Order.Minimal
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

-- Reduction Erdos552.erdos_552.parts.ii.R2.H2.R2 of step Erdos552.erdos_552.parts.ii.R2.H2
-- Credit: @MMexicann

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R2

open SimpleGraph Finset

-- Incidence estimate for independent exceptional points in a linear set system.
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (B : V → Finset V) (d : ℕ),
    (∀ x y, y ∈ B x → x ∈ B y) →
    (∀ x y, x ≠ y → ∀ u ∈ B x, u ∈ B y → ∀ v ∈ B x, v ∈ B y → u = v) →
    (∀ x y, d < (B x).card → d < (B y).card → y ∉ B x) →
    let s := (univ.filter fun x => d < (B x).card).card
    s * (d+1)^2 ≤ (Fintype.card V - s) * (d+s)

-- In a single strip between consecutive squares, test only symmetric arrays
-- with at most sqrt(14 d^3) exceptional rows. The strict inequality detects
-- a collision among the two-step paths, using only off-diagonal entries.
def H2 : Prop := ∀ k : ℕ, ∃ n d : ℕ, (k+1)^2 ≤ d ∧ (d+k)^2 ≤ n ∧ n ≤ (d+k+1)^2 ∧
    ∀ B : Fin (n+d) → Finset (Fin (n+d)), (∀ x, x ∉ B x) →
    (∀ x y, y ∈ B x → x ∈ B y) → (∀ x, d ≤ (B x).card) →
    (univ.filter fun x => d < (B x).card).card ^ 2 ≤ 14 * d^3 →
    (∑ p ∈ (univ : Finset (Fin (n+d))).offDiag, (B p.1 ∩ B p.2).card) <
      ∑ p ∈ (univ : Finset (Fin (n+d))).offDiag, (B p.1 ∩ B p.2).card ^ 2

lemma few_exceptions {k d n s : ℕ} (hk : (k+1)^2 ≤ d) (hn : n ≤ (d+k+1)^2)
    (hs : s ≤ n+d) (h : s * (d+1)^2 ≤ (n+d-s) * (d+s)) : s^2 ≤ 14 * d^3 := by
  have ha : n + d ≤ d^2 + 2*(k+1)*d + 2*d := by nlinarith
  have hb : n + d ≤ 5*d^2 := by
    have hk' : k+1 ≤ d := by nlinarith
    nlinarith [Nat.mul_le_mul_right d hk']
  have hc : s * (d+1)^2 + s * (d+s) ≤ (n+d)*(d+s) := by
    have ht := Nat.add_le_add h (le_refl (s * (d+s)))
    rwa [← Nat.add_mul, Nat.sub_add_cancel hs] at ht
  have hd : s^2 ≤ 5*d^3 + 2*(k+1)*d*s := by
    nlinarith only [hc, Nat.mul_le_mul_right d hb, Nat.mul_le_mul_right s ha,
      Nat.zero_le s, Nat.zero_le (d*s)]
  nlinarith only [hd, Nat.mul_le_mul_right (d^2) hk, two_mul_le_add_sq s (2*(k+1)*d)]

-- Raising the degree threshold on a fixed vertex set gives the short strip.
lemma normalize_order {n d k : ℕ} (h : (d + ((k+1)^2 + k + 1))^2 ≤ n) :
    ∃ n' b : ℕ, n'+b = n+d ∧ d ≤ b ∧ (k+1)^2 ≤ b ∧
      (b+k)^2 ≤ n' ∧ n' ≤ (b+k+1)^2 := by
  let P (i : ℕ) := (i+k)^2+i ≤ n+d
  let _ : DecidablePred P := fun i => Nat.decLe _ _
  let b := Nat.findGreatest P (n+d)
  let a := d + (k+1)^2
  have ha : P a := by
    change (a+k)^2+a ≤ n+d
    rw [show d + ((k+1)^2 + k + 1) = a+k+1 by dsimp [a]; omega] at h
    nlinarith only [h, Nat.zero_le a, Nat.zero_le k, Nat.zero_le d]
  have hm : a ≤ n+d := by unfold P at ha; omega
  have hab : a ≤ b := Nat.le_findGreatest hm ha
  have hb : (b+k)^2 + b ≤ n+d := Nat.findGreatest_spec hm ha
  have hc : ¬ P (b+1) := by
    intro ht
    have hu := ht
    unfold P at hu
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self b) (by omega) ht
  change ¬ (b+1+k)^2 + (b+1) ≤ n+d at hc
  rw [show b+1+k = b+k+1 by omega] at hc
  refine ⟨n+d-b, b, by omega, ?_, ?_, by omega, by omega⟩ <;> dsimp [a] at hab <;> omega

lemma collision_energy {N : ℕ} (B : Fin N → Finset (Fin N))
    {x y u v : Fin N} (hxy : x ≠ y) (huv : u ≠ v)
    (hu : u ∈ B x ∩ B y) (hv : v ∈ B x ∩ B y) :
    (∑ p ∈ (univ : Finset (Fin N)).offDiag, (B p.1 ∩ B p.2).card) <
      ∑ p ∈ (univ : Finset (Fin N)).offDiag, (B p.1 ∩ B p.2).card ^ 2 := by
  refine sum_lt_sum (fun p _ => ?_) ⟨(x,y), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hxy⟩, ?_⟩
  · let r := (B p.1 ∩ B p.2).card
    change r ≤ r^2
    rw [sq]
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_left _ h
  · have h : 1 < (B x ∩ B y).card := one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
    change (B x ∩ B y).card < (B x ∩ B y).card ^ 2
    nlinarith

-- Conversely the proposed energy obstruction follows from the original step.
lemma necessary (h : OMA.R_Erdos552_erdos_552_parts_ii_R2.H2) : H2 := by
  intro k
  obtain ⟨n, d, hn, avoid⟩ := h ((k+1)^2 + k + 1)
  obtain ⟨m, b, he, hdb, hb, hlo, hhi⟩ := normalize_order hn
  rw [← he] at avoid
  refine ⟨m, b, hb, hlo, hhi, ?_⟩
  intro B hloop hsym hmin _
  let G : SimpleGraph (Fin (m+b)) :=
    { Adj := fun x y => y ∈ B x
      symm := ⟨fun x y hxy => hsym x y hxy⟩
      loopless := ⟨hloop⟩ }
  let _ : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (y ∈ B x))
  have hcard (x) : G.degree x = (B x).card := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    exact G.mem_neighborFinset x y
  have hc : (cycleGraph 4).IsContained G := by
    by_contra hno
    obtain ⟨x, hx⟩ := avoid G hno
    rw [hcard] at hx
    exact hx.not_ge (hdb.trans (hmin x))
  obtain ⟨f⟩ := hc
  refine collision_energy B (x := f 0) (y := f 2) (u := f 1) (v := f 3)
    (fun e => (by decide : (0 : Fin 4) ≠ 2) (f.injective e))
    (fun e => (by decide : (1 : Fin 4) ≠ 3) (f.injective e)) ?_ ?_
  · exact mem_inter.mpr ⟨f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 1)⟩
  · exact mem_inter.mpr ⟨f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 3),
      f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos59.erdos_59.variants.c4.lean#L3543-L3571 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean#L31-L57 (via LTS Wiki)
/-- Two distinct common neighbors give the four-cycle x, u, y, v. -/
lemma common_unique {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ (SimpleGraph.cycleGraph 4).IsContained G) :
    ∀ x y, x ≠ y → ∀ u ∈ G.neighborFinset x, u ∈ G.neighborFinset y →
      ∀ v ∈ G.neighborFinset x, v ∈ G.neighborFinset y → u = v := by
  intro x y hxy u hxu hyu v hxv hyv
  simp only [SimpleGraph.mem_neighborFinset] at hxu hyu hxv hyv
  by_contra huv
  let f : Fin 4 → V := fun i =>
    if i = 0 then x else if i = 1 then u else if i = 2 then y else v
  have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have inj : Function.Injective f := by
    intro i j
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;>
      simp [f, hxy, hxy.symm, huv, Ne.symm huv, hxu.ne, hxu.ne', hyu.ne, hyu.ne',
        hxv.ne, hxv.ne', hyv.ne, hyv.ne']
  have edges : ∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j →
      ((i = 0 ∨ i = 2) ∧ (j = 1 ∨ j = 3)) ∨ ((i = 1 ∨ i = 3) ∧ (j = 0 ∨ j = 2)) := by
    decide
  refine h ⟨⟨⟨f, ?_⟩, inj⟩⟩
  intro i j hij
  rcases edges i j hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    first
    | exact hxu | exact hxv | exact hyu | exact hyv
    | exact hxu.symm | exact hxv.symm | exact hyu.symm | exact hyv.symm

-- Take an inclusion-minimal spanning subgraph of minimum degree at least d.
lemma minimal_graph {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (h : ∀ x, d ≤ G.degree x) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧
      (∀ x, d ≤ H.degree x) ∧ (∀ x y, d < H.degree x → d < H.degree y → ¬ H.Adj x y) := by
  let P (J : SimpleGraph V) := ∃ (_ : DecidableRel J.Adj), ∀ z, d ≤ J.degree z
  obtain ⟨H, hHG, hH, hmin⟩ :=
    exists_minimal_le_of_wellFoundedLT P G ⟨inferInstance, h⟩
  obtain ⟨inst, hd⟩ := hH
  let _ : DecidableRel H.Adj := inst
  refine ⟨H, inst, hHG, hd, ?_⟩
  intro x y hx hy hxy
  classical
  let K := H.deleteEdges {s(x, y)}
  have hKH : K ≤ H := SimpleGraph.deleteEdges_le _
  have hK : P K := by
    refine ⟨inferInstance, ?_⟩
    intro z
    have keep {v : V} (hv : v ∈ H.neighborFinset z) (hne : s(z, v) ≠ s(x, y)) :
        v ∈ K.neighborFinset z := by
      apply (K.mem_neighborFinset z v).mpr
      exact SimpleGraph.deleteEdges_adj.mpr
        ⟨(H.mem_neighborFinset z v).mp hv, fun he => hne (Set.mem_singleton_iff.mp he)⟩
    by_cases hz : ∃ w, s(z, w) = s(x, y)
    · obtain ⟨w, hw⟩ := hz
      have hdz : d < H.degree z := by
        rcases Sym2.eq_iff.mp hw with ⟨hzx, _⟩ | ⟨hzy, _⟩
        · rw [hzx]
          exact hx
        · rw [hzy]
          exact hy
      have hsub : (H.neighborFinset z).erase w ⊆ K.neighborFinset z := by
        intro v hv
        obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
        exact keep hv fun he => hne (Sym2.congr_right.mp (he.trans hw.symm))
      calc
        d ≤ H.degree z - 1 := by omega
        _ ≤ ((H.neighborFinset z).erase w).card := Finset.pred_card_le_card_erase
        _ ≤ K.degree z := Finset.card_le_card hsub
    · have hsub : H.neighborFinset z ⊆ K.neighborFinset z :=
        fun v hv => keep hv fun he => hz ⟨v, he⟩
      exact (hd z).trans (Finset.card_le_card hsub)
  have hHK : H ≤ K := hmin hK hKH
  exact (SimpleGraph.deleteEdges_adj.mp (hHK hxy)).2 (Set.mem_singleton _)

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2.H2 := by
  intro count obstruct k
  obtain ⟨n, d, hk, hlo, hhi, energy⟩ := obstruct k
  refine ⟨n, d, hlo, ?_⟩
  intro G inst hfree
  by_contra! hmin
  obtain ⟨H, dec, hHG, hdeg, hind⟩ := minimal_graph G d hmin
  let _ : DecidableRel H.Adj := dec
  have hc : ¬ (cycleGraph 4).IsContained H := fun h => hfree (h.mono_right hHG)
  let B (x : Fin (n+d)) := H.neighborFinset x
  have hs : ∀ x y, y ∈ B x → x ∈ B y := fun x y h =>
    (H.mem_neighborFinset y x).mpr ((H.mem_neighborFinset x y).mp h).symm
  have hu := common_unique H hc
  have hi : ∀ x y, d < (B x).card → d < (B y).card → y ∉ B x := by
    intro x y hx hy hxy
    exact hind x y hx hy ((H.mem_neighborFinset x y).mp hxy)
  have he := count (Fin (n+d)) B d hs hu hi
  dsimp only at he
  rw [Fintype.card_fin] at he
  have hh : (univ.filter fun x => d < (B x).card).card ≤ n+d := by
    simpa using card_le_card (filter_subset (fun x => d < (B x).card) univ)
  have hl : ∀ x, x ∉ B x := by simp [B]
  have hlt := energy B hl hs hdeg (few_exceptions hk hhi hh he)
  apply hlt.not_ge
  apply sum_le_sum
  intro p hp
  have hne := (mem_offDiag.mp hp).2.2
  have hcard : (B p.1 ∩ B p.2).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu' v hv
    exact hu _ _ hne u (mem_inter.mp hu').1 (mem_inter.mp hu').2
      v (mem_inter.mp hv).1 (mem_inter.mp hv).2
  rw [sq]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (B p.1 ∩ B p.2).card hcard

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R2
