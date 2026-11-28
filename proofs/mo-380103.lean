import OMAStatements.S_mo_380103

namespace OMA.Mo380103

open Matrix Finset OMA.S_mo_380103

lemma real_trace_mul_self_eq_eigenvalues_sq {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, (hA.eigenvalues i)^2 := by
  let D : Matrix V V ℝ := diagonal hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U
  have he : A = e D := by
    simpa [e, U, D, Function.comp_def] using hA.spectral_theorem
  have hemul : e (D * D) = e D * e D := map_mul e D D
  calc
    (A * A).trace = (e (D * D)).trace := by rw [hemul, ← he]
    _ = (D * D).trace := by
      simp only [e, Unitary.conjStarAlgAut_apply]
      rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]

lemma real_trace_sq_le_rank_mul_sum_sq {V : Type} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    A.trace^2 ≤ (A.rank : ℝ) * ∑ i, ∑ j, (A i j)^2 := by
  classical
  let I := Finset.univ.filter fun i => hA.eigenvalues i ≠ 0
  have hcard : I.card = A.rank := by
    rw [hA.rank_eq_rank_diagonal, Matrix.rank_diagonal]
    exact (Fintype.card_subtype _).symm
  have hsum : (∑ i ∈ I, hA.eigenvalues i) = ∑ i, hA.eigenvalues i := by
    dsimp [I]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : hA.eigenvalues i = 0 <;> simp [hi]
  have hsq : (∑ i ∈ I, (hA.eigenvalues i)^2) ≤ ∑ i, (hA.eigenvalues i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
  have htrace : (A * A).trace = ∑ i, ∑ j, (A i j)^2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hA.isSymm.apply i j, pow_two]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) hA.eigenvalues
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hsum, hcard] at hcs
  rw [hA.trace_eq_sum_eigenvalues]
  exact hcs.trans (mul_le_mul_of_nonneg_left (by
    rwa [← htrace, real_trace_mul_self_eq_eigenvalues_sq hA]) (Nat.cast_nonneg _))

lemma real_rank_bound (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : V → ℕ) (k : ℕ) (hk : 0 < k) (hK : ∀ i, k ≤ K i)
    (hdeg : degrees G K) : Fintype.card V * k ≤ (mat ℝ G K).rank * (k + 2) := by
  classical
  let M := mat ℝ G K
  let w : V → ℝ := fun i => (Real.sqrt (K i : ℝ))⁻¹
  let D : Matrix V V ℝ := diagonal w
  let A := D * M * D
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hKR (i : V) : (k : ℝ) ≤ K i := by exact_mod_cast hK i
  have hKpos (i : V) : (0 : ℝ) < K i := hkR.trans_le (hKR i)
  have hwsq (i : V) : (w i)^2 = (K i : ℝ)⁻¹ := by
    simp [w, inv_pow, Real.sq_sqrt (hKpos i).le]
  have hAapp (i j : V) : A i j = w i * M i j * w j := by
    simp [A, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hMsymm : M.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    by_cases hij : i = j
    · subst j
      rfl
    · simp [M, mat, Matrix.diagonal_apply, hij, Ne.symm hij, SimpleGraph.adjMatrix_apply,
        G.adj_comm i j]
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <|
    Matrix.IsSymm.ext fun i j => by
      rw [hAapp j i, hAapp i j, hMsymm.apply i j]
      ring
  have hAii (i : V) : A i i = 1 := by
    rw [hAapp]
    have hMii : M i i = (K i : ℝ) := by simp [M, mat, SimpleGraph.adjMatrix_apply]
    rw [hMii]
    calc
      _ = (w i)^2 * (K i : ℝ) := by ring
      _ = 1 := by rw [hwsq, inv_mul_cancel₀ (hKpos i).ne']
  have hAtrace : A.trace = (Fintype.card V : ℝ) := by simp [Matrix.trace, Matrix.diag, hAii]
  have hRrow (i : V) : (∑ j, (A i j)^2) ≤ 1 + 2 / (k : ℝ) := by
    let c := (K i : ℝ)⁻¹ * (k : ℝ)⁻¹
    have hsumAdj : (∑ j, if G.Adj i j then c else 0) = 2 / (k : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hdeg i]
      push_cast
      calc
        _ = 2 * ((K i : ℝ) * (K i : ℝ)⁻¹) * (k : ℝ)⁻¹ := by dsimp [c]; ring
        _ = _ := by rw [mul_inv_cancel₀ (hKpos i).ne', mul_one, div_eq_mul_inv]
    calc
      _ ≤ ∑ j, ((if i = j then 1 else 0) + (if G.Adj i j then c else 0)) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hij : i = j
        · subst j
          simp [hAii]
        · have hMij : M i j = if G.Adj i j then 1 else 0 := by
            simp [M, mat, hij, SimpleGraph.adjMatrix_apply]
          rw [hAapp, hMij]
          by_cases hadj : G.Adj i j
          · simp only [hij, hadj, if_true, if_false, zero_add, mul_one, mul_pow, hwsq]
            exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hKpos j) hkR).2 (hKR j))
              (inv_nonneg.mpr (hKpos i).le)
          · simp [hij, hadj]
      _ = _ := by rw [Finset.sum_add_distrib, hsumAdj]; simp
  have hsum : (∑ i, ∑ j, (A i j)^2) ≤ (Fintype.card V : ℝ) * (1 + 2 / (k : ℝ)) := by
    calc
      _ ≤ ∑ _i : V, (1 + 2 / (k : ℝ)) := Finset.sum_le_sum fun i _ => hRrow i
      _ = _ := by simp [nsmul_eq_mul, mul_add]
  have hRank : A.rank ≤ M.rank :=
    (Matrix.rank_mul_le_left (D * M) D).trans (Matrix.rank_mul_le_right D M)
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Nat.pos_of_ne_zero hV
  have hineq : (Fintype.card V : ℝ)^2 ≤
      (M.rank : ℝ) * ((Fintype.card V : ℝ) * (1 + 2 / (k : ℝ))) := by
    calc
      _ = A.trace^2 := by rw [hAtrace]
      _ ≤ (A.rank : ℝ) * ∑ i, ∑ j, (A i j)^2 := real_trace_sq_le_rank_mul_sum_sq hA
      _ ≤ _ := mul_le_mul (by exact_mod_cast hRank) hsum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)
  have hscale := mul_le_mul_of_nonneg_right hineq hkR.le
  have hleft : (Fintype.card V : ℝ)^2 * (k : ℝ) =
      Fintype.card V * ((Fintype.card V : ℝ) * (k : ℝ)) := by ring
  have hright : (M.rank : ℝ) * (Fintype.card V * (1 + 2 / (k : ℝ))) * k =
      Fintype.card V * ((M.rank : ℝ) * (k + 2)) := by
    field_simp [hkR.ne'] <;> ring
  rw [hleft, hright] at hscale
  exact_mod_cast (le_of_mul_le_mul_left hscale hn)

end OMA.Mo380103

namespace OMA.Mo380103

open Finset Matrix OMA.S_mo_380103

theorem mod_rank_bound (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : V → ℕ) (u p : ℕ)
    [Fact p.Prime] (hpos : ∀ i, 0 < K i) (hle : ∀ i, K i ≤ u)
    (hdeg : degrees G K) :
    Fintype.card V ≤ (mat (ZMod p) G K).rank * (2 * u + 1) := by
  classical
  let M := mat (ZMod p) G K
  let supp (v : V → ZMod p) : Finset V := univ.filter fun j => v j ≠ 0
  obtain ⟨B, hB, hcard, hspan, -⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn (ZMod p) (Set.range M.row)
  have hrow_card (i : V) : (supp (M.row i)).card ≤ 2 * u + 1 := by
    have hsupport : supp (M.row i) ⊆ insert i (univ.filter (G.Adj i)) := by
      intro j hj
      by_cases hij : i = j
      · simp [hij]
      · by_cases hadj : G.Adj i j
        · simp [hadj]
        · have hnonzero : M.row i j ≠ 0 := (mem_filter.mp hj).2
          exact (hnonzero (by simp [M, mat, Matrix.row_apply, hij, hadj])).elim
    calc
      (supp (M.row i)).card ≤ (insert i (univ.filter (G.Adj i))).card :=
        card_le_card hsupport
      _ ≤ (univ.filter (G.Adj i)).card + 1 := card_insert_le _ _
      _ = 2 * K i + 1 := by rw [hdeg i]
      _ ≤ 2 * u + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hle i)) 1
  have hcover : (univ : Finset V) ⊆ B.biUnion supp := by
    intro j _
    by_contra hj
    have hdegree : 0 < (univ.filter (G.Adj j)).card := by
      rw [hdeg j]
      exact Nat.mul_pos (by decide) (hpos j)
    obtain ⟨i, hi⟩ := card_pos.mp hdegree
    have hadj : G.Adj i j := (mem_filter.mp hi).2.symm
    have hne : i ≠ j := hadj.ne
    have hval : M.row i j = 1 := by
      simp [M, mat, Matrix.row_apply, hne, hadj]
    have hrow : M.row i ∈ Submodule.span (ZMod p) (B : Set (V → ZMod p)) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self i)
    have hz : M.row i j = 0 := by
      refine Submodule.span_induction (p := fun v _ => v j = 0) ?_ ?_ ?_ ?_ hrow
      · intro v hv
        by_contra h
        apply hj
        exact mem_biUnion.mpr ⟨v, hv, by simp [supp, h]⟩
      · rfl
      · intro v w _ _ hv hw
        simp [Pi.add_apply, hv, hw]
      · intro a v _ hv
        simp [Pi.smul_apply, hv]
    exact one_ne_zero (hval.symm.trans hz)
  calc
    Fintype.card V = (univ : Finset V).card := by simp
    _ ≤ (B.biUnion supp).card := card_le_card hcover
    _ ≤ B.card * (2 * u + 1) := by
      apply card_biUnion_le_card_mul
      intro v hv
      obtain ⟨i, rfl⟩ := hB (show v ∈ (B : Set (V → ZMod p)) from hv)
      exact hrow_card i
    _ = (mat (ZMod p) G K).rank * (2 * u + 1) := by
      rw [hcard, Matrix.rank_eq_finrank_span_row]

end OMA.Mo380103

namespace OMA.Mo380103

open Matrix Finset OMA.S_mo_380103

lemma part_degree {h s k : ℕ} (x : Fin h × Fin s × Fin k) :
    (Finset.univ.filter ((partGraph h s k).Adj x)).card = (s - 1) * k := by
  have he :
      Finset.univ.filter ((partGraph h s k).Adj x) =
      ({x.1} : Finset (Fin h)) ×ˢ
        ((Finset.univ.erase x.2.1) ×ˢ (Finset.univ : Finset (Fin k))) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_erase, and_true]
    change (x.1 = y.1 ∧ x.2.1 ≠ y.2.1) ↔ y.1 = x.1 ∧ y.2.1 ≠ x.2.1
    exact ⟨fun t => ⟨t.1.symm, Ne.symm t.2⟩, fun t => ⟨t.1.symm, Ne.symm t.2⟩⟩
  rw [he, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

def part_value {h : ℕ} (z : Fin h × Fin 2 → ℝ) (i : Fin h) (a : Fin 3) : ℝ :=
  if a = 0 then z (i, 0) else if a = 1 then z (i, 1) else -z (i, 0) - z (i, 1)

def part_vector {h k : ℕ} :
    (Fin h × Fin 2 → ℝ) →ₗ[ℝ] (Fin h × Fin 3 × Fin k → ℝ) where
  toFun z x := part_value z x.1 x.2.1
  map_add' z w := by
    ext x
    by_cases h₀ : x.2.1 = 0
    · simp [part_value, h₀]
    by_cases h₁ : x.2.1 = 1
    · simp [part_value, h₁]
    simp [part_value, h₀, h₁]
    ring
  map_smul' r z := by
    ext x
    by_cases h₀ : x.2.1 = 0
    · simp [part_value, h₀]
    by_cases h₁ : x.2.1 = 1
    · simp [part_value, h₁]
    simp [part_value, h₀, h₁]
    ring

lemma part_vector_annihilated {h k : ℕ} (z : Fin h × Fin 2 → ℝ) :
    (mat ℝ (partGraph h 3 k) (fun _ => k)).mulVecLin (part_vector z) = 0 := by
  have hadj (i : Fin h) (a : Fin 3) (j : Fin k) :
      ((partGraph h 3 k).adjMatrix ℝ *ᵥ part_vector z) (i, a, j) =
        ∑ b : Fin 3, (k : ℝ) * (if a ≠ b then part_value z i b else 0) := by
    calc
      _ = ∑ r : Fin h, ∑ b : Fin 3, ∑ _ : Fin k,
          (if i = r ∧ a ≠ b then part_value z r b else 0) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          SimpleGraph.adjMatrix_apply, part_vector, LinearMap.coe_mk, ite_mul, one_mul, zero_mul]
        rfl
      _ = ∑ r : Fin h, ∑ b : Fin 3,
          (k : ℝ) * (if i = r ∧ a ≠ b then part_value z r b else 0) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · simp
  ext x
  rcases x with ⟨i, a, j⟩
  change ((mat ℝ (partGraph h 3 k) (fun _ => k)) *ᵥ part_vector z) (i, a, j) = 0
  rw [mat, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hadj]
  change (k : ℝ) * part_value z i a +
    (∑ b : Fin 3, (k : ℝ) * (if a ≠ b then part_value z i b else 0)) = 0
  fin_cases a <;> simp [Fin.sum_univ_three, part_value] <;> ring

lemma real_rank_examples : ∀ h k : ℕ, 0 < k →
    degrees (partGraph h 3 k) (fun _ => k) ∧
      (mat ℝ (partGraph h 3 k) (fun _ => k)).rank + 2 * h ≤ 3 * h * k := by
  intro h k hk
  constructor
  · intro x
    simpa using part_degree x
  let A := mat ℝ (partGraph h 3 k) (fun _ => k)
  let T := A.mulVecLin
  let L : (Fin h × Fin 2 → ℝ) →ₗ[ℝ] LinearMap.ker T :=
    part_vector.codRestrict _ (fun z => LinearMap.mem_ker.mpr (part_vector_annihilated z))
  have hL : Function.Injective L := by
    intro z w hz
    funext x
    rcases x with ⟨i, a⟩
    let j : Fin k := ⟨0, hk⟩
    have hvec := congrArg Subtype.val hz
    have hzero := congrFun hvec (i, (0 : Fin 3), j)
    have hone := congrFun hvec (i, (1 : Fin 3), j)
    fin_cases a
    · simpa [L, part_vector, part_value] using hzero
    · simpa [L, part_vector, part_value] using hone
  have hker := LinearMap.finrank_le_finrank_of_injective hL
  have hwhole := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hker hwhole
  simp only [Fintype.card_prod, Fintype.card_fin] at hker hwhole
  change A.rank + 2 * h ≤ 3 * h * k
  change A.rank + Module.finrank ℝ (LinearMap.ker T) = h * (3 * k) at hwhole
  calc
    A.rank + 2 * h ≤ A.rank + Module.finrank ℝ (LinearMap.ker T) := by
      simpa [mul_comm] using Nat.add_le_add_left hker A.rank
    _ = 3 * h * k := by rw [hwhole]; ac_rfl

lemma mod_rank_examples : ∀ (h p : ℕ) [Fact p.Prime],
    degrees (partGraph h 2 (2 * p)) (fun _ => p) ∧
      (mat (ZMod p) (partGraph h 2 (2 * p)) (fun _ => p)).rank = 2 * h := by
  intro h p hp
  constructor
  · intro x
    simpa using part_degree x
  let I := Fin h × Fin 2 × Fin (2 * p)
  let P := Fin h × Fin 2
  let A : Matrix I I (ZMod p) := mat (ZMod p) (partGraph h 2 (2 * p)) (fun _ => p)
  have hA (x y : I) : A x y = if x.1 = y.1 ∧ x.2.1 ≠ y.2.1 then 1 else 0 := by
    simp [A, mat]
    rfl
  let U : Matrix I P (ZMod p) := fun x b => if (x.1, x.2.1) = b then 1 else 0
  let W : Matrix P I (ZMod p) := fun b y => if b.1 = y.1 ∧ b.2 ≠ y.2.1 then 1 else 0
  have hfactor : U * W = A := by
    ext x y
    rw [Matrix.mul_apply, hA, Finset.sum_eq_single (x.1, x.2.1)]
    · simp [U, W]
    · intro b _ hb
      simp [U, Ne.symm hb]
    · simp
  have hu : A.rank ≤ 2 * h := by
    rw [← hfactor]
    calc
      (U * W).rank ≤ W.rank := Matrix.rank_mul_le_right U W
      _ ≤ 2 * h := by
        simpa [P, mul_comm] using Matrix.rank_le_card_height W
  let flip : Fin 2 → Fin 2 := fun a => if a = 0 then 1 else 0
  have hflip (a b : Fin 2) : a ≠ flip b ↔ a = b := by
    fin_cases a <;> fin_cases b <;> decide
  let j : Fin (2 * p) := ⟨0, Nat.mul_pos (by decide) hp.out.pos⟩
  let rowRep : P → I := fun b => (b.1, b.2, j)
  let colRep : P → I := fun b => (b.1, flip b.2, j)
  have hsub : A.submatrix rowRep colRep = (1 : Matrix P P (ZMod p)) := by
    ext (x : P) (y : P)
    rcases x with ⟨i, a⟩
    rcases y with ⟨l, b⟩
    rw [Matrix.submatrix_apply, hA, Matrix.one_apply]
    simp [rowRep, colRep, hflip]
  have hl := Matrix.rank_submatrix_le A rowRep colRep
  rw [hsub, Matrix.rank_one] at hl
  exact le_antisymm hu (by simpa [P, mul_comm] using hl)

end OMA.Mo380103

open OMA.Mo380103 in
theorem OMA.solution : type_of% @OMA.S_mo_380103.main := by
  exact ⟨real_rank_bound, mod_rank_bound, real_rank_examples, mod_rank_examples⟩
