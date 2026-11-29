import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1
-- Credit: @MMexicann
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith


open Finset
open Classical
open scoped BigOperators

namespace RichLineOutput

variable {Point : Type*}
abbrev Triple (Point : Type*) := Point × Point × Point

private theorem points_ne {W Z : Finset Point} (h : Disjoint W Z)
    {x y : Point} (hx : x ∈ W) (hy : y ∈ Z) : x ≠ y := by
  rintro rfl
  exact Finset.disjoint_left.mp h hx hy

variable [AddCommGroup Point] [Module ℝ Point]

private def pairLine (e : Point × Point) : AffineSubspace ℝ Point :=
  line[ℝ, e.1, e.2]

private def tripleLine (e : Triple Point) : AffineSubspace ℝ Point :=
  line[ℝ, e.1, e.2.1]

private theorem lines_of_triple {a b c : Point} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hc : c ∈ line[ℝ, a, b]) :
    line[ℝ, a, c] = line[ℝ, a, b] ∧ line[ℝ, b, c] = line[ℝ, a, b] := by
  have hcol := collinear_insert_of_mem_affineSpan_pair hc
  have heq := hcol.affineSpan_eq_of_ne (by simp : a ∈ ({c, a, b} : Set Point))
    (by simp : b ∈ ({c, a, b} : Set Point)) hab
  exact ⟨(hcol.affineSpan_eq_of_ne (by simp) (by simp) hac).trans heq.symm,
    (hcol.affineSpan_eq_of_ne (by simp) (by simp) hbc).trans heq.symm⟩

private theorem tripartite_lines {W1 W2 W3 : Finset Point} {T : Finset (Triple Point)}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1]) (e : Triple Point) (he : e ∈ T) :
    line[ℝ, e.1, e.2.2] = tripleLine e ∧ line[ℝ, e.2.1, e.2.2] = tripleLine e := by
  obtain ⟨hx, hy, hz, hcol⟩ := hT e he
  exact lines_of_triple (points_ne h12 hx hy) (points_ne h13 hx hz)
    (points_ne h23 hy hz) hcol

theorem crossPairProjectionUnique {W1 W2 W3 : Finset Point} {T : Finset (Triple Point)}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (Triple Point)).InjOn (fun e => line[ℝ, e.1, e.2.1])) :
    (T : Set (Triple Point)).InjOn (fun e => (e.1, e.2.1)) ∧
      (T : Set (Triple Point)).InjOn (fun e => (e.1, e.2.2)) ∧
      (T : Set (Triple Point)).InjOn (fun e => (e.2.1, e.2.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hef
    exact hinj he hf (congrArg pairLine hef)
  · intro e he f hf hef
    exact hinj he hf ((tripartite_lines h12 h13 h23 hT e he).1.symm.trans
      ((congrArg pairLine hef).trans (tripartite_lines h12 h13 h23 hT f hf).1))
  · intro e he f hf hef
    exact hinj he hf ((tripartite_lines h12 h13 h23 hT e he).2.symm.trans
      ((congrArg pairLine hef).trans (tripartite_lines h12 h13 h23 hT f hf).2))

private theorem projected_lines [DecidableEq Point] {T S : Finset (Triple Point)} {X Y : Finset Point}
    (proj : Triple Point → Point × Point) (hST : S ⊆ T)
    (hproj : S.image proj = X ×ˢ Y)
    (hline : ∀ e ∈ T, pairLine (proj e) = tripleLine e)
    (hinj : (T : Set (Triple Point)).InjOn tripleLine) :
    S.card = X.card * Y.card ∧ S.image tripleLine = (X ×ˢ Y).image pairLine := by
  have hpi : (S : Set (Triple Point)).InjOn proj := by
    intro e he f hf hef
    exact hinj (hST he) (hST hf) (by rw [← hline e (hST he), ← hline f (hST hf), hef])
  constructor
  · have hc := Finset.card_image_of_injOn hpi
    rw [hproj, Finset.card_product] at hc
    exact hc.symm
  · calc
      S.image tripleLine = S.image (pairLine ∘ proj) :=
        Finset.image_congr fun e he => (hline e (hST he)).symm
      _ = (S.image proj).image pairLine := (Finset.image_image).symm
      _ = (X ×ˢ Y).image pairLine := by rw [hproj]

theorem richLineOutput [DecidableEq Point] (W1 W2 W3 : Finset Point) (T : Finset (Triple Point))
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (Triple Point)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (A B C : Finset Point) (hA : A ⊆ W1) (hB : B ⊆ W2) (hC : C ⊆ W3)
    (hAc : A.card = 2) (hBc : B.card = 2) (hCc : C.card = 2)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, ∃ z, (x, y, z) ∈ T)
    (hAC : ∀ x ∈ A, ∀ z ∈ C, ∃ y, (x, y, z) ∈ T)
    (hBC : ∀ y ∈ B, ∀ z ∈ C, ∃ x, (x, y, z) ∈ T)
    (hnone : ∀ e ∈ T, ¬(e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C)) :
    (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
    (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
    (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
    (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z]) := by
  classical
  have hl := tripartite_lines h12 h13 h23 hT
  let TAB := T.filter fun e => e.1 ∈ A ∧ e.2.1 ∈ B
  let TAC := T.filter fun e => e.1 ∈ A ∧ e.2.2 ∈ C
  let TBC := T.filter fun e => e.2.1 ∈ B ∧ e.2.2 ∈ C
  let projAB : Triple Point → Point × Point := fun e => (e.1, e.2.1)
  let projAC : Triple Point → Point × Point := fun e => (e.1, e.2.2)
  let projBC : Triple Point → Point × Point := fun e => (e.2.1, e.2.2)
  have hpAB : TAB.image projAB = A ×ˢ B := by
    ext xy
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e, heT, rfl⟩
      exact Finset.mem_product.mpr (Finset.mem_filter.mp heT).2
    · intro he
      rcases Finset.mem_product.mp he with ⟨hx, hy⟩
      rcases hAB xy.1 hx xy.2 hy with ⟨z, hz⟩
      exact Finset.mem_image.mpr
        ⟨(xy.1, xy.2, z), Finset.mem_filter.mpr ⟨hz, hx, hy⟩, Prod.ext rfl rfl⟩
  have hpAC : TAC.image projAC = A ×ˢ C := by
    ext xz
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e, heT, rfl⟩
      exact Finset.mem_product.mpr (Finset.mem_filter.mp heT).2
    · intro he
      rcases Finset.mem_product.mp he with ⟨hx, hz⟩
      rcases hAC xz.1 hx xz.2 hz with ⟨y, hy⟩
      exact Finset.mem_image.mpr
        ⟨(xz.1, y, xz.2), Finset.mem_filter.mpr ⟨hy, hx, hz⟩, Prod.ext rfl rfl⟩
  have hpBC : TBC.image projBC = B ×ˢ C := by
    ext yz
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨e, heT, rfl⟩
      exact Finset.mem_product.mpr (Finset.mem_filter.mp heT).2
    · intro he
      rcases Finset.mem_product.mp he with ⟨hy, hz⟩
      rcases hBC yz.1 hy yz.2 hz with ⟨x, hx⟩
      exact Finset.mem_image.mpr
        ⟨(x, yz.1, yz.2), Finset.mem_filter.mpr ⟨hx, hy, hz⟩, Prod.ext rfl rfl⟩
  have htAB : TAB ⊆ T := Finset.filter_subset _ _
  have htAC : TAC ⊆ T := Finset.filter_subset _ _
  have htBC : TBC ⊆ T := Finset.filter_subset _ _
  obtain ⟨hcAB, hlAB⟩ := projected_lines projAB htAB hpAB (fun _ _ => rfl) hinj
  obtain ⟨hcAC, hlAC⟩ := projected_lines projAC htAC hpAC (fun e he => (hl e he).1) hinj
  obtain ⟨hcBC, hlBC⟩ := projected_lines projBC htBC hpBC (fun e he => (hl e he).2) hinj
  have hdABAC : Disjoint TAB TAC := Finset.disjoint_left.mpr fun e h1 h2 =>
    hnone e (htAB h1)
      ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h1).2.2,
        (Finset.mem_filter.mp h2).2.2⟩
  have hdABBC : Disjoint TAB TBC := Finset.disjoint_left.mpr fun e h1 h2 =>
    hnone e (htAB h1)
      ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h1).2.2,
        (Finset.mem_filter.mp h2).2.2⟩
  have hdACBC : Disjoint TAC TBC := Finset.disjoint_left.mpr fun e h1 h2 =>
    hnone e (htAC h1)
      ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1,
        (Finset.mem_filter.mp h1).2.2⟩
  have hts : TAB ∪ TAC ∪ TBC ⊆ T := Finset.union_subset (Finset.union_subset htAB htAC) htBC
  have hcard : (TAB ∪ TAC ∪ TBC).card = 12 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdABBC, hdACBC⟩),
      Finset.card_union_of_disjoint hdABAC, hcAB, hcAC, hcBC, hAc, hBc, hCc]
  have hi : ((TAB ∪ TAC ∪ TBC : Finset (Triple Point)) : Set (Triple Point)).InjOn tripleLine :=
    fun _ he _ hf hef => hinj (hts he) (hts hf) hef
  have hlinecard : ((TAB ∪ TAC ∪ TBC).image tripleLine).card = 12 :=
    (Finset.card_image_of_injOn hi).trans hcard
  rw [Finset.image_union, Finset.image_union, hlAB, hlAC, hlBC] at hlinecard
  refine ⟨hlinecard, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨z, he⟩ := hAB x hx y hy
    obtain ⟨_, _, hz, hcol⟩ := hT (x, y, z) he
    have hzA : z ∉ A := fun ha => Finset.disjoint_left.mp h13 (hA ha) hz
    have hzB : z ∉ B := fun hb => Finset.disjoint_left.mp h23 (hB hb) hz
    have hzC : z ∉ C := fun hc => hnone (x, y, z) he ⟨hx, hy, hc⟩
    exact ⟨z, hz, by simp [hzA, hzB, hzC], hcol⟩
  · intro x hx z hz
    obtain ⟨y, he⟩ := hAC x hx z hz
    obtain ⟨_, hy, _, _⟩ := hT (x, y, z) he
    have hyA : y ∉ A := fun ha => Finset.disjoint_left.mp h12 (hA ha) hy
    have hyB : y ∉ B := fun hb => hnone (x, y, z) he ⟨hx, hb, hz⟩
    have hyC : y ∉ C := fun hc => Finset.disjoint_left.mp h23 hy (hC hc)
    refine ⟨y, hy, by simp [hyA, hyB, hyC], ?_⟩
    rw [(hl (x, y, z) he).1]
    exact right_mem_affineSpan_pair ℝ x y
  · intro y hy z hz
    obtain ⟨x, he⟩ := hBC y hy z hz
    obtain ⟨hx, _, _, _⟩ := hT (x, y, z) he
    have hxA : x ∉ A := fun ha => hnone (x, y, z) he ⟨ha, hy, hz⟩
    have hxB : x ∉ B := fun hb => Finset.disjoint_left.mp h12 hx (hB hb)
    have hxC : x ∉ C := fun hc => Finset.disjoint_left.mp h13 hx (hC hc)
    refine ⟨x, hx, by simp [hxA, hxB, hxC], ?_⟩
    rw [(hl (x, y, z) he).2]
    exact left_mem_affineSpan_pair ℝ x y

end RichLineOutput


open AffineSubspace
open SimpleGraph.TripartiteFromTriangles

theorem designatedTriangleSubtype
    (W₁ W₂ W₃ : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (_h12 : Disjoint W₁ W₂) (h13 : Disjoint W₁ W₃) (h23 : Disjoint W₂ W₃)
    (hT : ∀ e ∈ T, e.1 ∈ W₁ ∧ e.2.1 ∈ W₂ ∧ e.2.2 ∈ W₃ ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (↑T : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2))).InjOn (fun e => line[ℝ, e.1, e.2.1])) :
    ∃ U : Finset (W₁ × W₂ × W₃),
      U.card = T.card ∧ ExplicitDisjoint U ∧ T.card ≤ (W₁ ∪ W₂ ∪ W₃).card ^ 2 ∧
      ∀ q : W₁ × W₂ × W₃, q ∈ U ↔ (q.1.val, q.2.1.val, q.2.2.val) ∈ T := by
  classical
  let embed : T ↪ (W₁ × W₂ × W₃) :=
    { toFun := fun e => (⟨e.val.1, (hT e.val e.property).1⟩,
      ⟨e.val.2.1, (hT e.val e.property).2.1⟩, ⟨e.val.2.2, (hT e.val e.property).2.2.1⟩)
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun q : W₁ × W₂ × W₃ => (q.1.val, q.2.1.val, q.2.2.val)) h }
  let U := T.attach.map embed
  have hmem (q : W₁ × W₂ × W₃) : q ∈ U ↔ (q.1.val, q.2.1.val, q.2.2.val) ∈ T := by
    constructor
    · intro hq
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hq
      exact e.property
    · intro hq
      let e : T := ⟨_, hq⟩
      refine Finset.mem_map.mpr ⟨e, Finset.mem_attach _ _, ?_⟩
      exact Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
  have span13 (e) (he : e ∈ T) : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] := by
    obtain ⟨h1, h2, h3, hline⟩ := hT e he
    refine affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hline ?_
    intro heq
    exact (Finset.disjoint_left.mp h13 h1) (by simpa only [heq] using h3)
  have span23 (e) (he : e ∈ T) : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] := by
    obtain ⟨h1, h2, h3, hline⟩ := hT e he
    refine affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hline ?_
    intro heq
    exact (Finset.disjoint_left.mp h23 h2) (by simpa only [heq] using h3)
  have hExplicit : ExplicitDisjoint U := by
    constructor
    · intro a b c a' h h'
      have h₁ := (hmem (a, b, c)).mp h
      have h₂ := (hmem (a', b, c)).mp h'
      exact Subtype.ext (congrArg Prod.fst (hinj h₁ h₂ ((span23 _ h₁).symm.trans (span23 _ h₂))))
    · intro a b c b' h h'
      have h₁ := (hmem (a, b, c)).mp h
      have h₂ := (hmem (a, b', c)).mp h'
      exact Subtype.ext (congrArg (fun e => e.2.1)
        (hinj h₁ h₂ ((span13 _ h₁).symm.trans (span13 _ h₂))))
    · intro a b c c' h h'
      have h₁ := (hmem (a, b, c)).mp h
      have h₂ := (hmem (a, b, c')).mp h'
      exact Subtype.ext (congrArg (fun e => e.2.2) (hinj h₁ h₂ rfl))
  have hpair : T.card ≤ W₁.card * W₂.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun e => (e.1, e.2.1)) ?_ ?_
    · intro e he
      exact Finset.mem_product.mpr ⟨(hT e he).1, (hT e he).2.1⟩
    · intro a ha b hb h
      apply hinj ha hb
      change (a.1, a.2.1) = (b.1, b.2.1) at h
      have hcoords := Prod.mk.inj h
      change line[ℝ, a.1, a.2.1] = line[ℝ, b.1, b.2.1]
      rw [hcoords.1, hcoords.2]
  have h1 : W₁.card ≤ (W₁ ∪ W₂ ∪ W₃).card :=
    Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
  have h2 : W₂.card ≤ (W₁ ∪ W₂ ∪ W₃).card :=
    Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
  have hbound : T.card ≤ (W₁ ∪ W₂ ∪ W₃).card ^ 2 := by
    rw [pow_two]
    exact hpair.trans (Nat.mul_le_mul h1 h2)
  exact ⟨U, by simp [U], hExplicit, hbound, hmem⟩


open SimpleGraph SimpleGraph.TripartiteFromTriangles

theorem tripartiteShadowTriangleDensity
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (T : Finset (α × β × γ)) [ExplicitDisjoint T]
    {η : ℝ} {n : ℕ} (hn : Fintype.card α + Fintype.card β + Fintype.card γ = n)
    (hT : η * (n : ℝ)^2 ≤ (T.card : ℝ)) :
    ∃ U : Finset (α × β × γ),
      triangleRemovalBound η * (n : ℝ)^3 ≤ (U.card : ℝ) ∧
      ∀ q ∈ U,
        (∃ c, (q.1, q.2.1, c) ∈ T) ∧
        (∃ b, (q.1, b, q.2.2) ∈ T) ∧
        (∃ a, (a, q.2.1, q.2.2) ∈ T) := by
  classical
  let U := Finset.univ.filter (fun q : α × β × γ =>
    (∃ c, (q.1, q.2.1, c) ∈ T) ∧
    (∃ b, (q.1, b, q.2.2) ∈ T) ∧
    (∃ a, (a, q.2.1, q.2.2) ∈ T))
  have hfar : (graph T).FarFromTriangleFree η := by
    apply farFromTriangleFree
    simpa only [hn, Nat.cast_pow] using hT
  have hn' : Fintype.card (α ⊕ β ⊕ γ) = n := by
    simpa only [Fintype.card_sum, Nat.add_assoc] using hn
  have hclique : triangleRemovalBound η * (n : ℝ)^3 ≤
      (((graph T).cliqueFinset 3).card : ℝ) := by
    simpa only [hn'] using hfar.le_card_cliqueFinset
  have hsub : (graph T).cliqueFinset 3 ⊆ U.map toTriangle := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
    exact Finset.mem_map.mpr ⟨(a, b, c),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Graph.in₀₁_iff.mp hab,
        Graph.in₀₂_iff.mp hac, Graph.in₁₂_iff.mp hbc⟩, habc⟩
  refine ⟨U, hclique.trans (Nat.cast_le.mpr ?_), fun q hq => (Finset.mem_filter.mp hq).2⟩
  simpa only [Finset.card_map] using Finset.card_le_card hsub


open scoped BigOperators

private noncomputable def filteredCard {α : Type*} [Fintype α] (P : α → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem filteredCard_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    filteredCard P = (Finset.univ.filter P).card := by
  classical
  unfold filteredCard
  congr 1
  ext a
  simp

private theorem filteredCard_equiv {α β : Type*} [Fintype α] [Fintype β]
    (P : β → Prop) (e : α ≃ β) : filteredCard (fun a => P (e a)) = filteredCard P := by
  classical
  unfold filteredCard
  refine Finset.card_bij (fun a _ => e a) (by simp) (fun _ _ _ _ h => e.injective h) ?_
  intro b hb
  exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩

private theorem filteredCard_fiber {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) :
    filteredCard (fun z : α × β => P z.1 z.2) = ∑ b : β, filteredCard (fun a => P a b) := by
  classical
  unfold filteredCard
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro b _
  refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    simpa only [hz.2] using hz.1
  · intro z hz w hw heq
    exact Prod.ext heq ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hw).2.symm)
  · intro a ha
    exact ⟨(a, b), by simpa using ha, rfl⟩

private theorem filteredCard_double_fiber {α : Type*} [Fintype α] (P : α → Prop) :
    filteredCard (fun z : α × α => P z.1 ∧ P z.2) = filteredCard P ^ 2 := by
  classical
  unfold filteredCard
  rw [pow_two, ← Finset.card_product]
  congr 1
  ext z
  simp

private theorem filteredCard_double {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) :
    (filteredCard (fun z : α × β => P z.1 z.2) : ℝ) ^ 2 ≤
      (Fintype.card β : ℝ) *
        (filteredCard (fun z : (α × α) × β => P z.1.1 z.2 ∧ P z.1.2 z.2) : ℝ) := by
  rw [filteredCard_fiber P,
    filteredCard_fiber (fun (a : α × α) (b : β) => P a.1 b ∧ P a.2 b)]
  have hfiber (b : β) : filteredCard (fun z : α × α => P z.1 b ∧ P z.2 b) =
      filteredCard (fun a => P a b) ^ 2 := filteredCard_double_fiber (fun a => P a b)
  simp only [hfiber, Nat.cast_sum, Nat.cast_pow]
  simpa only [Finset.card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β))
      (f := fun b => (filteredCard (fun a => P a b) : ℝ)))

private theorem filteredCard_amplify {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) (a n : ℝ) (m : ℕ) (ha : 0 ≤ a) (hn : 0 < n)
    (hβ : (Fintype.card β : ℝ) ≤ n ^ m)
    (h : a * n ^ (m + 1) ≤ (filteredCard (fun z : α × β => P z.1 z.2) : ℝ)) :
    a ^ 2 * n ^ (m + 2) ≤
      (filteredCard (fun z : (α × α) × β => P z.1.1 z.2 ∧ P z.1.2 z.2) : ℝ) := by
  apply le_of_mul_le_mul_left _ (pow_pos hn m)
  calc
    n ^ m * (a ^ 2 * n ^ (m + 2)) = (a * n ^ (m + 1)) ^ 2 := by
      simp only [pow_add]
      ring
    _ ≤ (filteredCard (fun z : α × β => P z.1 z.2) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ ≤ (Fintype.card β : ℝ) *
        (filteredCard (fun z : (α × α) × β => P z.1.1 z.2 ∧ P z.1.2 z.2) : ℝ) :=
      filteredCard_double P
    _ ≤ n ^ m *
        (filteredCard (fun z : (α × α) × β => P z.1.1 z.2 ∧ P z.1.2 z.2) : ℝ) := by
      gcongr

private def rotateProd {α β γ : Type*} : (α × β × γ) ≃ (β × α × γ) where
  toFun z := (z.2.1, z.1, z.2.2)
  invFun z := (z.2.1, z.1, z.2.2)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨b, a, c⟩; rfl

private def cycleProd {α β γ : Type*} : (α × β × γ) ≃ (β × γ × α) where
  toFun z := (z.2.1, z.2.2, z.1)
  invFun z := (z.2.2, z.1, z.2.1)
  left_inv := by rintro ⟨a, b, c⟩; rfl
  right_inv := by rintro ⟨b, c, a⟩; rfl

set_option maxHeartbeats 600000 in
private theorem tripartiteDoubling {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (U : Finset (α × β × γ)) (δ n : ℝ) (hδ : 0 ≤ δ) (hn : 0 < n)
    (hα : (Fintype.card α : ℝ) ≤ n) (hβ : (Fintype.card β : ℝ) ≤ n)
    (hγ : (Fintype.card γ : ℝ) ≤ n) (hU : δ * n ^ 3 ≤ (U.card : ℝ)) :
    open Classical in
    δ ^ 8 * n ^ 6 ≤ ((Finset.univ.filter (fun q : (α × α) × (β × β) × (γ × γ) =>
      ∀ i j k : Bool, ((if i then q.1.2 else q.1.1),
        (if j then q.2.1.2 else q.2.1.1), if k then q.2.2.2 else q.2.2.1) ∈ U)).card : ℝ) := by
  classical
  let P1 (a : α) (z : β × γ) := (a, z.1, z.2) ∈ U
  let P2 (b : β) (z : (α × α) × γ) := P1 z.1.1 (b, z.2) ∧ P1 z.1.2 (b, z.2)
  let P3 (c : γ) (z : (α × α) × (β × β)) := P2 z.2.1 (z.1, c) ∧ P2 z.2.2 (z.1, c)
  have hinit : δ * n ^ (2 + 1) ≤ (filteredCard (fun z : α × β × γ => P1 z.1 z.2) : ℝ) := by
    have hu : (Finset.univ.filter fun z : α × β × γ => P1 z.1 z.2) = U := by
      ext z
      simp [P1]
    simpa only [filteredCard_filter, hu] using hU
  have hsize1 : (Fintype.card (β × γ) : ℝ) ≤ n ^ 2 := by
    simp only [Fintype.card_prod, Nat.cast_mul, pow_two]
    gcongr
  have hsize2 : (Fintype.card ((α × α) × γ) : ℝ) ≤ n ^ 3 := by
    rw [show n ^ 3 = n * n * n by ring]
    simp only [Fintype.card_prod, Nat.cast_mul]
    gcongr
  have hsize3 : (Fintype.card ((α × α) × (β × β)) : ℝ) ≤ n ^ 4 := by
    rw [show n ^ 4 = (n * n) * (n * n) by ring]
    simp only [Fintype.card_prod, Nat.cast_mul]
    gcongr
  have hmove2 : filteredCard (fun z : β × (α × α) × γ => P2 z.1 z.2) =
      filteredCard (fun z : (α × α) × β × γ => P1 z.1.1 z.2 ∧ P1 z.1.2 z.2) :=
    filteredCard_equiv (fun z : (α × α) × β × γ => P1 z.1.1 z.2 ∧ P1 z.1.2 z.2)
      (rotateProd : (β × (α × α) × γ) ≃ _)
  have hmove3 : filteredCard (fun z : γ × (α × α) × (β × β) => P3 z.1 z.2) =
      filteredCard (fun z : (β × β) × (α × α) × γ => P2 z.1.1 z.2 ∧ P2 z.1.2 z.2) :=
    filteredCard_equiv (fun z : (β × β) × (α × α) × γ => P2 z.1.1 z.2 ∧ P2 z.1.2 z.2)
      ((cycleProd : (γ × (α × α) × (β × β)) ≃ _).trans rotateProd)
  have hstep1 := filteredCard_amplify P1 δ n 2 hδ hn hsize1 hinit
  have hstep2 := filteredCard_amplify P2 (δ ^ 2) n 3 (by positivity) hn hsize2 (by
    rw [hmove2]
    exact hstep1)
  have hstep3 := filteredCard_amplify P3 ((δ ^ 2) ^ 2) n 4 (by positivity) hn hsize3 (by
    rw [hmove3]
    exact hstep2)
  have hfinish : filteredCard (fun z : (α × α) × (β × β) × (γ × γ) =>
      P3 z.2.2.1 (z.1, z.2.1) ∧ P3 z.2.2.2 (z.1, z.2.1)) =
      filteredCard (fun z : (γ × γ) × (α × α) × (β × β) => P3 z.1.1 z.2 ∧ P3 z.1.2 z.2) :=
    filteredCard_equiv (fun z : (γ × γ) × (α × α) × (β × β) => P3 z.1.1 z.2 ∧ P3 z.1.2 z.2)
      ((cycleProd : ((γ × γ) × (α × α) × (β × β)) ≃ _).symm)
  have hiff : (fun z : (α × α) × (β × β) × (γ × γ) =>
      P3 z.2.2.1 (z.1, z.2.1) ∧ P3 z.2.2.2 (z.1, z.2.1)) =
      (fun q : (α × α) × (β × β) × (γ × γ) =>
        ∀ i j k : Bool, ((if i then q.1.2 else q.1.1),
          (if j then q.2.1.2 else q.2.1.1), if k then q.2.2.2 else q.2.2.1) ∈ U) := by
    funext q
    apply propext
    constructor
    · rintro ⟨⟨⟨h000, h100⟩, ⟨h010, h110⟩⟩, ⟨⟨h001, h101⟩, ⟨h011, h111⟩⟩⟩ i j k
      cases i <;> cases j <;> cases k <;> assumption
    · intro h
      exact ⟨⟨⟨h false false false, h true false false⟩, ⟨h false true false, h true true false⟩⟩,
        ⟨⟨h false false true, h true false true⟩, ⟨h false true true, h true true true⟩⟩⟩
  rw [hiff, filteredCard_filter] at hfinish
  rw [hfinish]
  simpa only [← pow_mul] using hstep3



namespace LeftToSolve.Erdos101

open Finset
open scoped Classical

abbrev Six (α β γ : Type*) := (α × α) × (β × β) × (γ × γ)

def selectedTriple {α β γ : Type*} (i j k : Bool) (q : Six α β γ) : α × β × γ :=
  (if i then q.1.2 else q.1.1, if j then q.2.1.2 else q.2.1.1,
    if k then q.2.2.2 else q.2.2.1)

def cleanConfiguration {α β γ : Type*} (T : Finset (α × β × γ)) (q : Six α β γ) : Prop :=
  q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
    ∀ i j k : Bool, selectedTriple i j k q ∉ T

private def splitSelected {α β γ : Type*} (i j k : Bool) :
    Six α β γ ≃ (α × β × γ) × (α × β × γ) where
  toFun q := (selectedTriple i j k q, selectedTriple (!i) (!j) (!k) q)
  invFun q :=
    ((if i then q.2.1 else q.1.1, if i then q.1.1 else q.2.1),
     (if j then q.2.2.1 else q.1.2.1, if j then q.1.2.1 else q.2.2.1),
     (if k then q.2.2.2 else q.1.2.2, if k then q.1.2.2 else q.2.2.2))
  left_inv q := by cases i <;> cases j <;> cases k <;> rfl
  right_inv q := by cases i <;> cases j <;> cases k <;> rfl

private theorem cardInjToUniv {X Y : Type*} [Fintype Y]
    (s : Finset X) (f : X → Y) (hf : (s : Set X).InjOn f) :
    s.card ≤ Fintype.card Y := by
  simpa using Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf

theorem cleanConfiguration_count {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (n : ℕ) (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n) (hc : Fintype.card γ ≤ n)
    (T : Finset (α × β × γ)) (hT : T.card ≤ n^2) (s : Finset (Six α β γ)) :
    s.card ≤ (s.filter (cleanConfiguration T)).card + 11*n^5 := by
  classical
  let d₀ := (univ : Finset (Six α β γ)).filter (fun q => q.1.1 = q.1.2)
  let d₁ := (univ : Finset (Six α β γ)).filter (fun q => q.2.1.1 = q.2.1.2)
  let d₂ := (univ : Finset (Six α β γ)).filter (fun q => q.2.2.1 = q.2.2.2)
  let contains (b : Bool × Bool × Bool) :=
    (univ : Finset (Six α β γ)).filter (fun q => selectedTriple b.1 b.2.1 b.2.2 q ∈ T)
  have bound₀ : d₀.card ≤ n^5 := by
    have hi : d₀.card ≤ Fintype.card (α × (β × β) × (γ × γ)) := by
      refine cardInjToUniv d₀ (fun q => (q.1.1, q.2)) ?_
      intro x hx y hy hxy
      have ex : x.1.1 = x.1.2 := (Finset.mem_filter.mp hx).2
      have ey : y.1.1 = y.1.2 := (Finset.mem_filter.mp hy).2
      have h : x.1.1 = y.1.1 := congrArg (fun v : α × (β × β) × (γ × γ) => v.1) hxy
      exact Prod.ext (Prod.ext h (ex.symm.trans (h.trans ey)))
        (congrArg (fun v : α × (β × β) × (γ × γ) => v.2) hxy)
    calc
      _ ≤ Fintype.card α * ((Fintype.card β * Fintype.card β) *
          (Fintype.card γ * Fintype.card γ)) := by simpa only [Fintype.card_prod] using hi
      _ ≤ n*((n*n)*(n*n)) := by gcongr
      _ = n^5 := by ring
  have bound₁ : d₁.card ≤ n^5 := by
    have hi : d₁.card ≤ Fintype.card ((α × α) × β × (γ × γ)) := by
      refine cardInjToUniv d₁ (fun q => (q.1, q.2.1.1, q.2.2)) ?_
      intro x hx y hy hxy
      have ex : x.2.1.1 = x.2.1.2 := (Finset.mem_filter.mp hx).2
      have ey : y.2.1.1 = y.2.1.2 := (Finset.mem_filter.mp hy).2
      have h : x.2.1.1 = y.2.1.1 := congrArg (fun p => p.2.1) hxy
      exact Prod.ext (congrArg (fun v : (α × α) × β × (γ × γ) => v.1) hxy)
        (Prod.ext (Prod.ext h (ex.symm.trans (h.trans ey))) (congrArg (fun p => p.2.2) hxy))
    calc
      _ ≤ (Fintype.card α * Fintype.card α) *
          (Fintype.card β * (Fintype.card γ * Fintype.card γ)) := by
        simpa only [Fintype.card_prod] using hi
      _ ≤ (n*n)*(n*(n*n)) := by gcongr
      _ = n^5 := by ring
  have bound₂ : d₂.card ≤ n^5 := by
    have hi : d₂.card ≤ Fintype.card ((α × α) × (β × β) × γ) := by
      refine cardInjToUniv d₂ (fun q => (q.1, q.2.1, q.2.2.1)) ?_
      intro x hx y hy hxy
      have ex : x.2.2.1 = x.2.2.2 := (Finset.mem_filter.mp hx).2
      have ey : y.2.2.1 = y.2.2.2 := (Finset.mem_filter.mp hy).2
      have h : x.2.2.1 = y.2.2.1 := congrArg (fun p => p.2.2) hxy
      exact Prod.ext (congrArg (fun v : (α × α) × (β × β) × γ => v.1) hxy) (Prod.ext (congrArg (fun p => p.2.1) hxy)
        (Prod.ext h (ex.symm.trans (h.trans ey))))
    calc
      _ ≤ (Fintype.card α * Fintype.card α) *
          ((Fintype.card β * Fintype.card β) * Fintype.card γ) := by
        simpa only [Fintype.card_prod] using hi
      _ ≤ (n*n)*((n*n)*n) := by gcongr
      _ = n^5 := by ring
  have boundContains (b : Bool × Bool × Bool) : (contains b).card ≤ n^5 := by
    let f := splitSelected (α := α) (β := β) (γ := γ) b.1 b.2.1 b.2.2
    calc
      _ ≤ (T ×ˢ (univ : Finset (α × β × γ))).card := by
        refine Finset.card_le_card_of_injOn f ?_ f.injective.injOn
        intro q hq
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hq).2, Finset.mem_univ _⟩
      _ = T.card * (Fintype.card α * (Fintype.card β * Fintype.card γ)) := by
        simp only [Finset.card_product, Finset.card_univ, Fintype.card_prod]
      _ ≤ n^2 * (n*(n*n)) := by gcongr
      _ = n^5 := by ring
  let prescribed := (univ : Finset (Bool × Bool × Bool)).biUnion contains
  have boundPrescribed : prescribed.card ≤ 8*n^5 := by
    calc
      _ ≤ ∑ b ∈ (univ : Finset (Bool × Bool × Bool)), (contains b).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ (univ : Finset (Bool × Bool × Bool)), n^5 :=
        Finset.sum_le_sum fun b _ => boundContains b
      _ = 8*n^5 := by simp [Fintype.card_prod]
  let bad := d₀ ∪ d₁ ∪ d₂ ∪ prescribed
  have boundBad : bad.card ≤ 11*n^5 := by
    have hu₁ := Finset.card_union_le d₀ d₁
    have hu₂ := Finset.card_union_le (d₀ ∪ d₁) d₂
    have hu₃ := Finset.card_union_le (d₀ ∪ d₁ ∪ d₂) prescribed
    dsimp only [bad]
    omega
  have clean_iff (q : Six α β γ) : cleanConfiguration T q ↔ q ∉ bad := by
    simp only [cleanConfiguration, bad, d₀, d₁, d₂, prescribed, contains, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists,
      Prod.forall, ne_eq]
    tauto
  have hdelete : (s.filter (fun q => q ∈ bad)).card ≤ bad.card :=
    Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2
  have hkeep : s.filter (fun q => q ∉ bad) = s.filter (cleanConfiguration T) :=
    Finset.filter_congr fun q _ => (clean_iff q).symm
  have hpartition := Finset.card_filter_add_card_filter_not (s := s) (fun q => q ∈ bad)
  rw [hkeep] at hpartition
  omega

end LeftToSolve.Erdos101

namespace LeftToSolve.Erdos101

open Finset
open scoped Classical

private def richConfiguration {P : Type*} [AddCommGroup P] [Module ℝ P] [DecidableEq P]
    {W1 W2 W3 : Finset P} (q : Six W1 W2 W3) : Prop :=
  let A : Finset P := {q.1.1.val, q.1.2.val}
  let B : Finset P := {q.2.1.1.val, q.2.1.2.val}
  let C : Finset P := {q.2.2.1.val, q.2.2.2.val}
  A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
    (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
    (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
    (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
    (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z])

private theorem chooseInDoubleton {P : Type*} [DecidableEq P] (W : Finset P) (v : W × W) {x : P}
    (hx : x ∈ ({v.1.val, v.2.val} : Finset P)) :
    ∃ i : Bool, (if i then v.2 else v.1).val = x := by
  rcases Finset.mem_insert.mp hx with he | he
  · exact ⟨false, he.symm⟩
  · exact ⟨true, (Finset.mem_singleton.mp he).symm⟩

private theorem doubleton_subset {P : Type*} [DecidableEq P] (W : Finset P) (v : W × W) :
    ({v.1.val, v.2.val} : Finset P) ⊆ W := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact v.1.property
  · rw [Finset.mem_singleton.mp hx]
    exact v.2.property

private theorem doubleton_card {P : Type*} [DecidableEq P] (W : Finset P) (v : W × W) (hne : v.1 ≠ v.2) :
    ({v.1.val, v.2.val} : Finset P).card = 2 := by
  have hval : v.1.val ≠ v.2.val := fun h => hne (Subtype.ext h)
  rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hval),
    Finset.card_singleton]

private theorem certifiesRich {P : Type*} [AddCommGroup P] [Module ℝ P] [DecidableEq P]
    {W1 W2 W3 : Finset P} {T : Finset (P × P × P)}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hInj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (S : Finset (W1 × W2 × W3))
    (hS : ∀ z : W1 × W2 × W3, z ∈ S ↔ (z.1.val, z.2.1.val, z.2.2.val) ∈ T)
    (q : Six W1 W2 W3) (hclean : cleanConfiguration S q)
    (hshadow : ∀ i j k : Bool, let z := selectedTriple i j k q
      (∃ c, (z.1, z.2.1, c) ∈ S) ∧
      (∃ b, (z.1, b, z.2.2) ∈ S) ∧
      (∃ a, (a, z.2.1, z.2.2) ∈ S)) :
    richConfiguration q := by
  classical
  let A : Finset P := {q.1.1.val, q.1.2.val}
  let B : Finset P := {q.2.1.1.val, q.2.1.2.val}
  let C : Finset P := {q.2.2.1.val, q.2.2.2.val}
  obtain ⟨ha, hb, hc, hnone⟩ := hclean
  have hAc : A.card = 2 := doubleton_card W1 q.1 ha
  have hBc : B.card = 2 := doubleton_card W2 q.2.1 hb
  have hCc : C.card = 2 := doubleton_card W3 q.2.2 hc
  have hAB : ∀ x ∈ A, ∀ y ∈ B, ∃ z, (x, y, z) ∈ T := by
    intro x hx y hy
    obtain ⟨i, hi⟩ := chooseInDoubleton W1 q.1 hx
    obtain ⟨j, hj⟩ := chooseInDoubleton W2 q.2.1 hy
    obtain ⟨z, hz⟩ := (hshadow i j false).1
    have hm := (hS _).mp hz
    change ((if i then q.1.2 else q.1.1).val,
      (if j then q.2.1.2 else q.2.1.1).val, z.val) ∈ T at hm
    exact ⟨z.val, by simpa only [hi, hj] using hm⟩
  have hAC : ∀ x ∈ A, ∀ z ∈ C, ∃ y, (x, y, z) ∈ T := by
    intro x hx z hz
    obtain ⟨i, hi⟩ := chooseInDoubleton W1 q.1 hx
    obtain ⟨k, hk⟩ := chooseInDoubleton W3 q.2.2 hz
    obtain ⟨y, hy⟩ := (hshadow i false k).2.1
    have hm := (hS _).mp hy
    change ((if i then q.1.2 else q.1.1).val, y.val,
      (if k then q.2.2.2 else q.2.2.1).val) ∈ T at hm
    exact ⟨y.val, by simpa only [hi, hk] using hm⟩
  have hBC : ∀ y ∈ B, ∀ z ∈ C, ∃ x, (x, y, z) ∈ T := by
    intro y hy z hz
    obtain ⟨j, hj⟩ := chooseInDoubleton W2 q.2.1 hy
    obtain ⟨k, hk⟩ := chooseInDoubleton W3 q.2.2 hz
    obtain ⟨x, hx⟩ := (hshadow false j k).2.2
    have hm := (hS _).mp hx
    change (x.val, (if j then q.2.1.2 else q.2.1.1).val,
      (if k then q.2.2.2 else q.2.2.1).val) ∈ T at hm
    exact ⟨x.val, by simpa only [hj, hk] using hm⟩
  have hAvoid : ∀ e ∈ T, ¬(e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C) := by
    intro e he hABC
    obtain ⟨i, hi⟩ := chooseInDoubleton W1 q.1 hABC.1
    obtain ⟨j, hj⟩ := chooseInDoubleton W2 q.2.1 hABC.2.1
    obtain ⟨k, hk⟩ := chooseInDoubleton W3 q.2.2 hABC.2.2
    apply hnone i j k
    apply (hS _).mpr
    change ((if i then q.1.2 else q.1.1).val, (if j then q.2.1.2 else q.2.1.1).val,
      (if k then q.2.2.2 else q.2.2.1).val) ∈ T
    simpa only [hi, hj, hk] using he
  exact ⟨hAc, hBc, hCc, RichLineOutput.richLineOutput W1 W2 W3 T h12 h13 h23 hT hInj
    A B C (doubleton_subset W1 q.1) (doubleton_subset W2 q.2.1)
    (doubleton_subset W3 q.2.2) hAc hBc hCc hAB hAC hBC hAvoid⟩

end LeftToSolve.Erdos101


namespace LeftToSolve.Erdos101

open Finset SimpleGraph
open scoped Classical

private abbrev Point := EuclideanSpace ℝ (Fin 2)

private theorem sameFilter {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) : @Finset.filter α p d₁ s = @Finset.filter α p d₂ s := by
  rw [Subsingleton.elim d₁ d₂]

set_option maxHeartbeats 1200000 in
private theorem tripartiteRichStep :
    ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ W1 W2 W3 : Finset Point,
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    let n := (W1 ∪ W2 ∪ W3).card
    N ≤ n → ∀ T : Finset (Point × Point × Point), η * (n : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
    (T : Set (Point × Point × Point)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
    κ * (n : ℝ)^6 ≤ (univ.filter (fun q : (W1 × W1) × (W2 × W2) × (W3 × W3) =>
      let A : Finset Point := {q.1.1.val, q.1.2.val}
      let B : Finset Point := {q.2.1.1.val, q.2.1.2.val}
      let C : Finset Point := {q.2.2.1.val, q.2.2.2.val}
      A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
      (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
        ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
        ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
      (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
      (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
      (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z]))).card := by
  classical
  intro η hη
  let δ := SimpleGraph.triangleRemovalBound η
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hη
  have hδ8 : 0 < δ ^ 8 := pow_pos hδ 8
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1 : ℝ) (22 / δ ^ 8))
  refine ⟨δ ^ 8 / 2, by positivity, N, ?_⟩
  intro W1 W2 W3 h12 h13 h23 n hn T hTlarge hT hInj
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR : 0 < (n : ℝ) := by
    have h := (le_max_left (1 : ℝ) (22 / δ ^ 8)).trans (hN.trans hnN)
    linarith
  have hnthreshold : 22 ≤ (n : ℝ) * δ ^ 8 :=
    (div_le_iff₀ hδ8).mp ((le_max_right (1 : ℝ) (22 / δ ^ 8)).trans (hN.trans hnN))
  have hsum : Fintype.card W1 + Fintype.card W2 + Fintype.card W3 = n := by
    simp only [Fintype.card_coe]
    change W1.card + W2.card + W3.card = (W1 ∪ W2 ∪ W3).card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
      Finset.card_union_of_disjoint h12]
  have ha : Fintype.card W1 ≤ n := by omega
  have hb : Fintype.card W2 ≤ n := by omega
  have hc : Fintype.card W3 ≤ n := by omega
  obtain ⟨S, hST, hExplicit, hTBound, hSmem⟩ :=
    designatedTriangleSubtype W1 W2 W3 T h12 h13 h23 hT hInj
  letI : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint S := hExplicit
  have hSlarge : η * (n : ℝ)^2 ≤ (S.card : ℝ) := by simpa only [hST] using hTlarge
  obtain ⟨U, hU, hShadow⟩ := tripartiteShadowTriangleDensity S hsum hSlarge
  let configs := (univ : Finset (Six W1 W2 W3)).filter
    (fun q => ∀ i j k : Bool, selectedTriple i j k q ∈ U)
  have hconfigs : δ ^ 8 * (n : ℝ)^6 ≤ (configs.card : ℝ) := by
    convert tripartiteDoubling U δ _ hδ.le hnR
      (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb) (Nat.cast_le.mpr hc) hU using 2
    apply congrArg Finset.card
    unfold configs selectedTriple
    exact sameFilter _ _ _ _
  let retained := configs.filter (cleanConfiguration S)
  have hcount : (configs.card : ℝ) ≤ (retained.card : ℝ) + 11*(n : ℝ)^5 := by
    have hSBound : S.card ≤ n^2 := by simpa only [hST] using hTBound
    have hNat := cleanConfiguration_count n ha hb hc S hSBound configs
    exact_mod_cast hNat
  have habsorb : 11*(n : ℝ)^5 ≤ (δ ^ 8 / 2)*(n : ℝ)^6 := by
    have hsmall : 11 ≤ (n : ℝ) * δ ^ 8 / 2 := by linarith
    calc
      _ ≤ ((n : ℝ) * δ ^ 8 / 2) * (n : ℝ)^5 :=
        mul_le_mul_of_nonneg_right hsmall (pow_nonneg hnR.le _)
      _ = _ := by ring
  have hretained : (δ ^ 8 / 2)*(n : ℝ)^6 ≤ (retained.card : ℝ) := by
    linarith only [hconfigs, hcount, habsorb]
  apply hretained.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqConfig, hqClean⟩ := Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hQ := certifiesRich h12 h13 h23 hT hInj S hSmem q hqClean
    (fun i j k => hShadow _ ((Finset.mem_filter.mp hqConfig).2 i j k))
  exact hQ

end LeftToSolve.Erdos101


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R2_H2_R1.H1 := by
  exact LeftToSolve.Erdos101.tripartiteRichStep
