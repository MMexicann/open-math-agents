import OMAStatements.S_mo_495937

/-! The dimension-five example for https://mathoverflow.net/questions/495937.
The earlier formal proofs are credited to @amtamaddon and @colorcatalyst. -/

open OMA.S_mo_495937
open scoped BigOperators

private theorem euclidean_of_cube {n : ℕ} {x y : CubeFamily n} (h : CubeEquivalent x y) :
    EuclideanEquivalent x y := by
  rcases h with ⟨p, q, flip, hflip⟩
  refine ⟨p, fun i j => ?_⟩
  unfold squareDistance
  rw [← Equiv.sum_comp q (fun k => if x (p i) k = x (p j) k then (0 : ℕ) else 1)]
  apply Finset.sum_congr rfl
  intro k _
  rw [hflip i k, hflip j k]
  cases flip k <;> simp

private theorem euclidean_class_eq {n : ℕ} {x y : CubeFamily n} (h : EuclideanEquivalent x y) :
    {u | EuclideanEquivalent x u} = {u | EuclideanEquivalent y u} := by
  rcases h with ⟨p, hp⟩
  ext z
  change EuclideanEquivalent x z ↔ EuclideanEquivalent y z
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.trans p.symm, fun i j => ?_⟩
    calc
      _ = squareDistance x (r i) (r j) := by
        simpa using (hp (p.symm (r i)) (p.symm (r j))).symm
      _ = _ := hr i j
  · rintro ⟨r, hr⟩
    exact ⟨r.trans p, fun i j => (hp (r i) (r j)).trans (hr i j)⟩

private theorem cube_self {n : ℕ} (x : CubeFamily n) : CubeEquivalent x x :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => false, fun _ _ => rfl⟩

private theorem cube_of_class_eq {n : ℕ} {x y : CubeFamily n}
    (h : {u | CubeEquivalent x u} = {u | CubeEquivalent y u}) : CubeEquivalent x y := by
  have hy : y ∈ {u | CubeEquivalent y u} := cube_self y
  rw [← h] at hy
  exact hy

private def familyA : CubeFamily 5 :=
  fun i j => (![0, 3, 5, 6, 15, 16] : Fin 6 → ℕ) i |>.testBit j.val

private def familyB : CubeFamily 5 :=
  fun i j => (![0, 12, 10, 9, 15, 16] : Fin 6 → ℕ) i |>.testBit j.val

set_option maxRecDepth 2048 in
private theorem familyA_full : FullDimensional familyA := by
  unfold FullDimensional
  decide +kernel

set_option maxRecDepth 2048 in
private theorem familyB_full : FullDimensional familyB := by
  unfold FullDimensional
  decide +kernel

private theorem families_congruent : EuclideanEquivalent familyA familyB := by
  refine ⟨Equiv.refl _, ?_⟩
  decide +kernel

-- Permuting vertices preserves the signed column sum. A coordinate flip negates it.
private def colBalance (x : CubeFamily 5) (j : Fin 5) : ℤ :=
  ∑ i : Fin 6, if x i j then 1 else -1

private theorem families_cube_distinct : ¬ CubeEquivalent familyA familyB := by
  rintro ⟨p, q, flip, hflip⟩
  have hA : colBalance familyA 0 = 0 := by decide +kernel
  have hB : ∀ j, colBalance familyB j ≠ 0 := by decide +kernel
  let j := q.symm 0
  have hq : q j = 0 := q.apply_symm_apply 0
  have hsum : colBalance familyB j =
      (if flip j then -1 else 1) * colBalance familyA (q j) := by
    unfold colBalance
    rw [← Equiv.sum_comp p (fun i => if familyA i (q j) then (1 : ℤ) else -1),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hflip]
    cases flip j <;> cases familyA (p i) (q j) <;> decide
  exact hB j (by rw [hsum, hq, hA, mul_zero])

private theorem card_image_lt_of_identified {α β γ : Type} (s : Finset α)
    [DecidableEq β] [DecidableEq γ] (c : α → β) (e : α → γ)
    (compatible : e.FactorsThrough c)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c a ≠ c b) (he : e a = e b) :
    (s.image e).card < (s.image c).card := by
  let f := Function.extend c e (fun _ => e a)
  have hf (x : α) : f (c x) = e x := compatible.extend_apply _ _
  have himage : (s.image c).image f = s.image e := by
    rw [Finset.image_image, compatible.extend_comp]
  rw [← himage]
  apply lt_of_le_of_ne Finset.card_image_le
  intro h
  exact hc (Finset.injOn_of_card_image_eq h (Finset.mem_image_of_mem _ ha)
    (Finset.mem_image_of_mem _ hb) ((hf a).trans (he.trans (hf b).symm)))

theorem OMA.solution : type_of% @OMA.S_mo_495937.main := by
  classical
  refine ⟨⟨familyA, familyB, familyA_full, familyB_full, families_congruent,
    families_cube_distinct⟩, ?_⟩
  unfold euclideanTypes cubeBasisOrbits
  refine card_image_lt_of_identified _ _ _ (fun {_ _} h =>
    euclidean_class_eq (euclidean_of_cube (cube_of_class_eq h))) ?_ ?_ ?_
      (euclidean_class_eq families_congruent)
  · simp [fullDimensionalFamilies, familyA_full]
  · simp [fullDimensionalFamilies, familyB_full]
  · intro h
    exact families_cube_distinct (cube_of_class_eq h)
