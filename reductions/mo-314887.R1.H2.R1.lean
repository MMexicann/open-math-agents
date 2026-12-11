import OMAReductions.R_mo_314887_R1

/-!
Box normality above CH, reduction by @MMexicann.

The local separation hypothesis is the saturated version of the fiber
argument from the CH proof. Compare BoxRudin.separated_on_nhds_of_fiber.

The new cover condition allows overlaps. At each index only the earlier
sets that meet the current one must form a family smaller than the bounding
number. We express that condition directly by eventual domination. It is an
open hypothesis here. The proof that this suffices uses the box topology
to take intersections locally, even for an uncountable set of predecessors.
-/

namespace OMA.R_mo_314887_R1_H2_R1

open Filter OMA.S_mo_314887

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-314887.R1.H1.lean#L470-L493 (via LTS Wiki)

/-- Separate two closed sets locally on a neighborhood invariant under finite changes. -/
def H1 : Prop :=
  letI : TopologicalSpace (ℕ → ℝ) := boxTopology
  ∀ A B : Set (ℕ → ℝ), IsClosed A → IsClosed B → Disjoint A B →
    ∀ x : ℕ → ℝ, ∃ O : Set (ℕ → ℝ), IsOpen O ∧ x ∈ O ∧
      (∀ u ∈ O, ∀ v : ℕ → ℝ, (∀ᶠ n in atTop, u n = v n) → v ∈ O) ∧
      SeparatedNhds (A ∩ O) (B ∩ O)

/-- Find a clopen refinement with small earlier overlaps, allowing empty pieces. -/
def H2 : Prop :=
  letI : TopologicalSpace (ℕ → ℝ) := boxTopology
  Cardinal.aleph 2 ≤ Cardinal.continuum.{0} →
    ∀ O : (ℕ → ℝ) → Set (ℕ → ℝ),
      (∀ x, IsOpen (O x) ∧ x ∈ O x ∧
        ∀ u ∈ O x, ∀ v : ℕ → ℝ, (∀ᶠ n in atTop, u n = v n) → v ∈ O x) →
      ∃ (D : (ℕ → ℝ) → Set (ℕ → ℝ)) (p : (ℕ → ℝ) → (ℕ → ℝ)),
        (∀ x, ∃ i, x ∈ D i) ∧
        (∀ i, IsClopen (D i) ∧ D i ⊆ O (p i) ∧
          ∀ u ∈ D i, ∀ v : ℕ → ℝ, (∀ᶠ n in atTop, u n = v n) → v ∈ D i) ∧
        ∀ i (f : (ℕ → ℝ) → ℕ → ℕ), ∃ g : ℕ → ℕ, ∀ j,
          WellOrderingRel j i → (D i ∩ D j).Nonempty → ∀ᶠ n in atTop, f j n ≤ g n

private lemma boxAround {S : Set (ℕ → ℝ)} (hs : @IsOpen _ boxTopology S)
    {x : ℕ → ℝ} (hx : x ∈ S) :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (∀ n, x n ∈ U n) ∧
      Set.pi Set.univ U ⊆ S := by
  change TopologicalSpace.GenerateOpen
    {B | ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ B = Set.pi Set.univ U} S at hs
  revert hx
  induction hs with
  | basic B h =>
    obtain ⟨U, hU, rfl⟩ := h
    exact fun hx => ⟨U, hU, fun n => hx n (Set.mem_univ _), Set.Subset.rfl⟩
  | univ =>
    exact fun _ => ⟨fun _ => Set.univ, fun _ => isOpen_univ,
      fun _ => Set.mem_univ _, Set.subset_univ _⟩
  | inter _ _ _ _ ih ik =>
    intro hx
    obtain ⟨U, hU, xu, su⟩ := ih hx.1
    obtain ⟨V, hV, xv, sv⟩ := ik hx.2
    exact ⟨fun n => U n ∩ V n, fun n => (hU n).inter (hV n), fun n => ⟨xu n, xv n⟩,
      fun _ hy => ⟨su (fun i hi => (hy i hi).1), sv (fun i hi => (hy i hi).2)⟩⟩
  | sUnion _ _ ih =>
    rintro ⟨T, ht, xt⟩
    obtain ⟨U, hU, xu, su⟩ := ih T ht xt
    exact ⟨U, hU, xu, su.trans (Set.subset_sUnion_of_mem ht)⟩

/-- A point outside a closed saturated set has a box that misses it even on the tail. -/
private lemma avoid {S : Set (ℕ → ℝ)} (hs : @IsClosed _ boxTopology S)
    (sat : ∀ u ∈ S, ∀ v : ℕ → ℝ, (∀ᶠ n in atTop, u n = v n) → v ∈ S)
    {x : ℕ → ℝ} (hx : x ∉ S) :
    ∃ f : ℕ → ℕ, ∀ y : ℕ → ℝ,
      (∀ᶠ n in atTop, dist (y n) (x n) < 1 / ((f n : ℝ) + 1)) → y ∉ S := by
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  obtain ⟨U, hU, xu, su⟩ := boxAround hs.isOpen_compl hx
  have small (n : ℕ) : ∃ k : ℕ, Metric.ball (x n) (1 / ((k : ℝ) + 1)) ⊆ U n := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU n) _ (xu n)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact ⟨k, (Metric.ball_subset_ball hk.le).trans hb⟩
  choose f hf using small
  refine ⟨f, ?_⟩
  intro y hy hys
  classical
  let z := fun n => if y n ∈ U n then y n else x n
  have hz : z ∈ Set.pi Set.univ U := by
    intro n _
    unfold z
    split
    · assumption
    · exact xu n
  apply su hz
  apply sat y hys
  exact hy.mono fun n hn => (if_pos (hf n (Metric.mem_ball.mpr hn))).symm

theorem main : H1 → H2 → OMA.R_mo_314887_R1.H2 := by
  intro hloc href hc
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  constructor
  intro A B ha hb hab
  choose O hO using hloc A B ha hb hab
  obtain ⟨D, p, hcov, hD, hbound⟩ := href hc O
    (fun x => ⟨(hO x).1, (hO x).2.1, (hO x).2.2.1⟩)
  let E := fun i => {x | x ∈ D i ∧ ∀ j, WellOrderingRel j i → x ∉ D j}
  have cover (x : ℕ → ℝ) : ∃ i, x ∈ E i := by
    obtain ⟨i, hi, hmin⟩ := WellOrderingRel.isWellOrder.wf.has_min
      {j | x ∈ D j} (hcov x)
    exact ⟨i, hi, fun j hji hj => hmin j hj hji⟩
  -- Subtracting all earlier clopens leaves an open set. At x choose a
  -- single smaller box that avoids every relevant predecessor on the tail.
  have op (i : ℕ → ℝ) : IsOpen (E i) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    have sep (j : ℕ → ℝ) : ∃ f : ℕ → ℕ, ∀ y : ℕ → ℝ,
        (∀ᶠ n in atTop, dist (y n) (x n) < 1 / ((f n : ℝ) + 1)) →
          WellOrderingRel j i → y ∉ D j := by
      by_cases hj : WellOrderingRel j i
      · obtain ⟨f, hf⟩ := avoid (hD j).1.isClosed (hD j).2.2 (hx.2 j hj)
        exact ⟨f, fun y h _ => hf y h⟩
      · exact ⟨fun _ => 0, fun _ _ h => (hj h).elim⟩
    choose f hf using sep
    obtain ⟨g, hg⟩ := hbound i f
    let V := fun n => Metric.ball (x n) (1 / ((g n : ℝ) + 1))
    have ov : IsOpen (Set.pi Set.univ V) :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (g := {B | ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ B = Set.pi Set.univ U})
        ⟨V, fun _ => Metric.isOpen_ball, rfl⟩
    refine ⟨D i ∩ Set.pi Set.univ V, ?_, (hD i).1.isOpen.inter ov, hx.1,
      fun n _ => Metric.mem_ball_self (by positivity)⟩
    rintro y ⟨hi, hy⟩
    refine ⟨hi, fun j hji hj => ?_⟩
    apply hf j y _ hji hj
    apply (hg j hji ⟨y, hi, hj⟩).mono
    intro n hn
    exact lt_of_lt_of_le (Metric.mem_ball.mp (hy n (Set.mem_univ _)))
      (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hn) le_rfl))
  have localSep (i : ℕ → ℝ) : SeparatedNhds (A ∩ O (p i)) (B ∩ O (p i)) :=
    (hO (p i)).2.2.2
  choose U V h using localSep
  refine ⟨⋃ i, E i ∩ U i, ⋃ i, E i ∩ V i,
    isOpen_iUnion (fun i => (op i).inter (h i).1),
    isOpen_iUnion (fun i => (op i).inter (h i).2.1), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi, (h i).2.2.1 ⟨hx, (hD i).2.1 hi.1⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi, (h i).2.2.2.1 ⟨hx, (hD i).2.1 hi.1⟩⟩
  · apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, hu⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj, hv⟩ := Set.mem_iUnion.mp hy
    rcases trichotomous_of WellOrderingRel i j with hij | rfl | hji
    · exact hj.2 i hij hi.1
    · exact Set.disjoint_left.mp (h i).2.2.2.2 hu hv
    · exact hi.2 j hji hj.1

end OMA.R_mo_314887_R1_H2_R1
