import OMAReductions.R_arxiv_2008_00573_R1_H2_R1_H2_R1

-- Credit: @MMexicann

/-!
Cut the map at an internal bridge and put a degree-one vertex at each cut end.
On the two resulting maps the vertices at the old endpoints retain their degrees.
To be able to reverse the operation after replacing one map we must remember which
face carries the new leaf. The extra vector r counts flags at leaves on each face.
The mark is therefore indistinguishable from any other leaf in the same face.

The two capped maps have Euler characteristics summing to the original one plus two.
Thus characteristic at most one is an inductive bound on at least one child.
In the remaining case use corner swaps, and single-edge twists and double-edge
swaps both on the given map and on its dual. These surgeries preserve the
vertex and face partitions, hence also the leaf flags. The only required conversion
theorem is for maps left over after these operations.
-/

open OMA.S_arxiv_2008_00573
namespace OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H2_R1

/-- Separating cut with neither endpoint a leaf. Cap both ends. -/
def H1 : Prop :=
  let P := fun {e m : ℕ} (M : FlagMap e) (t r : Fin m → ℕ) =>
    ∃ f : Flag e → Fin m, (∀ a b, f a = f b ↔ SameOrbit M.move {0, 1} a b) ∧
      (∀ j, {a | f a = j}.ncard = 2 * t j) ∧
      ∀ j, {a | f a = j ∧ M.move 1 a = M.move 2 a}.ncard = r j
  let add := fun {n : ℕ} (a : ℕ) (d : Fin n → ℕ) => Fin.cons (α := fun _ => ℕ) a d
  ∀ {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t r : Fin m → ℕ),
    HasDegrees M d t → P M t r → IsOrientable M →
    ∀ x : Flag e, M.move 1 x ≠ M.move 2 x →
      M.move 1 (M.move 0 x) ≠ M.move 2 (M.move 0 x) →
      ∀ A : Set (Flag e), x ∈ A → M.move 0 x ∉ A →
        (∀ i a, a ∈ A → M.move i a ∉ A → i = 0 ∧ (a = x ∨ a = M.move 2 x)) →
        ∃ (l k u v b c a h p q : ℕ) (D : Fin u → ℕ) (E : Fin v → ℕ)
          (T U : Fin b → ℕ) (W Z : Fin c → ℕ)
          (f : Fin n ≃ Fin (u + v)) (g : Fin m ≃ Fin (b + c + 1))
          (L : FlagMap l) (R : FlagMap k),
          1 < l ∧ 1 < k ∧ e + 1 = l + k ∧ d = Fin.append D E ∘ f ∧
          t = add (a + h + 2) (Fin.append T W) ∘ g ∧
          r = add (p + q) (Fin.append U Z) ∘ g ∧
          HasDegrees L (add 1 D) (add (a + 2) T) ∧ P L (add (a + 2) T) (add (p + 2) U) ∧
          HasDegrees R (add 1 E) (add (h + 2) W) ∧ P R (add (h + 2) W) (add (q + 2) Z) ∧
          IsOrientable L ∧ IsOrientable R

/-- Conversion when every nonpendant edge has distinct incident faces and every
loop in the primal graph separates in the dual. A pair of edges admitting
the parent's swap is excluded on both maps. Corner swaps are also excluded. -/
def H2 : Prop :=
  let P := fun {e m : ℕ} (M : FlagMap e) (t r : Fin m → ℕ) =>
    ∃ f : Flag e → Fin m, (∀ a b, f a = f b ↔ SameOrbit M.move {0, 1} a b) ∧
      (∀ j, {a | f a = j}.ncard = 2 * t j) ∧
      ∀ j, {a | f a = j ∧ M.move 1 a = M.move 2 a}.ncard = r j
  ∀ {e n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t r : Fin m → ℕ) (s : Flag e → Bool),
    let blocked := fun (A : FlagMap e) =>
      ∀ x y, x ≠ y → s x = s y → SameOrbit A.move {0, 1} x y →
        SameOrbit A.move {0, 1} (A.move 2 x) (A.move 2 y) →
        ¬ SameOrbit A.move {0, 1} x (A.move 2 x) →
        ¬ Relation.ReflTransGen (fun c d => ∃ i, A.move i c = d ∧
          ¬ (i = 0 ∧ (c = x ∨ c = A.move 0 x ∨ c = A.move 2 x ∨ c = A.move 0 (A.move 2 x) ∨
            c = y ∨ c = A.move 0 y ∨ c = A.move 2 y ∨ c = A.move 0 (A.move 2 y)))) x y
    0 < e → n + m ≤ e + 1 → HasDegrees M d t → P M t r → (∀ i a, s (M.move i a) ≠ s a) →
    (∀ x, M.move 1 x ≠ M.move 2 x →
      M.move 1 (M.move 0 x) ≠ M.move 2 (M.move 0 x) →
      ¬ SameOrbit M.move {0, 1} x (M.move 2 x)) →
    (∀ a b, a ≠ b → s a = s b → SameOrbit M.move {1, 2} a b → SameOrbit M.move {0, 1} a b →
      ¬ Relation.ReflTransGen (fun c d => ∃ i, M.move i c = d ∧
        ¬ (i = 1 ∧ (c = a ∨ c = M.move 1 a ∨ c = b ∨ c = M.move 1 b))) a b) →
    blocked M →
    (∃ D : FlagMap e, D.move 0 = M.move 2 ∧ D.move 1 = M.move 1 ∧ D.move 2 = M.move 0 ∧
      blocked D ∧ ∀ x, SameOrbit D.move {0, 1} x (D.move 2 x) →
        ¬ Relation.ReflTransGen (fun a b => ∃ i, D.move i a = b ∧
          ¬ (i = 0 ∧ (a = x ∨ a = D.move 0 x ∨ a = D.move 2 x ∨
            a = D.move 0 (D.move 2 x)))) x (D.move 0 x)) →
    ∃ N : FlagMap e, HasDegrees N d t ∧ P N t r ∧ ¬ IsOrientable N

/-- Splice at pendant ends in the designated faces. One nonorientable side suffices. -/
def H3 : Prop :=
  let P := fun {e m : ℕ} (M : FlagMap e) (t r : Fin m → ℕ) =>
    ∃ f : Flag e → Fin m, (∀ a b, f a = f b ↔ SameOrbit M.move {0, 1} a b) ∧
      (∀ j, {a | f a = j}.ncard = 2 * t j) ∧
      ∀ j, {a | f a = j ∧ M.move 1 a = M.move 2 a}.ncard = r j
  let add := fun {n : ℕ} (a : ℕ) (d : Fin n → ℕ) => Fin.cons (α := fun _ => ℕ) a d
  ∀ {e n m l k u v b c : ℕ} (a h p q : ℕ) (D : Fin u → ℕ) (E : Fin v → ℕ)
    (T U : Fin b → ℕ) (W Z : Fin c → ℕ)
    (f : Fin n ≃ Fin (u + v)) (g : Fin m ≃ Fin (b + c + 1))
    (L : FlagMap l) (R : FlagMap k),
    1 < l → 1 < k → e + 1 = l + k →
    HasDegrees L (add 1 D) (add (a + 2) T) → P L (add (a + 2) T) (add (p + 2) U) →
    HasDegrees R (add 1 E) (add (h + 2) W) → P R (add (h + 2) W) (add (q + 2) Z) →
    (¬ IsOrientable L ∨ ¬ IsOrientable R) →
    ∃ N : FlagMap e, HasDegrees N (Fin.append D E ∘ f) (add (a + h + 2) (Fin.append T W) ∘ g) ∧
      P N (add (a + h + 2) (Fin.append T W) ∘ g) (add (p + q) (Fin.append U Z) ∘ g) ∧
      ¬ IsOrientable N

/-- The accessible flags after cutting form one shore. Even among the four flags
of the removed edge only the two at x can be exits. -/
lemma shore {e : ℕ} (M : FlagMap e) (x : Flag e)
    (h : ¬ Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
      ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
        a = M.move 0 (M.move 2 x)))) x (M.move 0 x)) :
    ∃ A : Set (Flag e), x ∈ A ∧ M.move 0 x ∉ A ∧
      ∀ i a, a ∈ A → M.move i a ∉ A → i = 0 ∧ (a = x ∨ a = M.move 2 x) := by
  let cut := fun (i : Fin 3) (a : Flag e) => i = 0 ∧ (a = x ∨ a = M.move 0 x ∨
    a = M.move 2 x ∨ a = M.move 0 (M.move 2 x))
  let A := {b | Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧ ¬ cut i a) x b}
  have step {a : Flag e} (ha : a ∈ A) (i : Fin 3) (hi : ¬ cut i a) : M.move i a ∈ A :=
    Relation.ReflTransGen.tail ha ⟨i, rfl, hi⟩
  have hfar : M.move 0 (M.move 2 x) ∉ A := by
    rw [M.commute]
    intro ha
    have hb := step ha 2 (by simp [cut])
    rw [M.involutive 2 (M.move 0 x)] at hb
    exact h hb
  refine ⟨A, Relation.ReflTransGen.refl, h, ?_⟩
  intro i a ha hb
  obtain ⟨hi, hcase⟩ : cut i a := by
    by_contra hn
    exact hb (step ha i hn)
  refine ⟨hi, ?_⟩
  rcases hcase with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact (h ha).elim
  · exact Or.inr rfl
  · exact (hfar ha).elim

/-- Being a leaf flag is intrinsic to the partition into vertex orbits. -/
lemma leaf_of_same_vertex {e : ℕ} (M N : FlagMap e)
    (hv : ∀ a b, SameOrbit N.move {1, 2} a b ↔ SameOrbit M.move {1, 2} a b)
    (x : Flag e) (hx : M.move 1 x = M.move 2 x) : N.move 1 x = N.move 2 x := by
  have pair : ∀ a, SameOrbit M.move {1, 2} x a → a = x ∨ a = M.move 2 x := by
    intro a ha
    unfold SameOrbit at ha
    induction ha with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      obtain ⟨i, hi, rfl⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases ih with h | h <;> rw [h]
      · right
        rcases hi with rfl | rfl
        · exact hx
        · rfl
      · left
        rcases hi with rfl | rfl
        · rw [← hx, M.involutive 1 x]
        · exact M.involutive 2 x
  have toOther (i : Fin 3) (hi : i ∈ ({1, 2} : Finset (Fin 3))) :
      N.move i x = M.move 2 x :=
    (pair _ ((hv x _).mp (Relation.ReflTransGen.single ⟨i, hi, rfl⟩))).resolve_left
      (N.noFixedPoint i x)
  exact (toOther 1 (by decide)).trans (toOther 2 (by decide)).symm

/-- Duality is the transposition of the two outer moves. -/
lemma dual {e : ℕ} (M : FlagMap e) :
    ∃ D : FlagMap e, D.move 0 = M.move 2 ∧ D.move 2 = M.move 0 ∧ D.move 1 = M.move 1 ∧
      (∀ a b, SameOrbit D.move {0, 1} a b ↔ SameOrbit M.move {1, 2} a b) ∧
      (∀ a b, SameOrbit D.move {1, 2} a b ↔ SameOrbit M.move {0, 1} a b) ∧
      (IsOrientable D ↔ IsOrientable M) := by
  let σ := Equiv.swap (0 : Fin 3) 2
  let mv := fun i => M.move (σ i)
  have invol (i : Fin 3) : σ (σ i) = i := Equiv.swap_apply_self _ _ _
  have orbit (I J : Finset (Fin 3)) (h : ∀ i, i ∈ I ↔ σ i ∈ J) (a b : Flag e) :
      SameOrbit mv I a b ↔ SameOrbit M.move J a b := by
    have eq : (fun c d => ∃ i ∈ I, mv i c = d) =
        (fun c d => ∃ i ∈ J, M.move i c = d) := by
      funext c d
      apply propext
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨σ i, (h i).mp hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨σ i, (h _).mpr (by rwa [invol]), by simp only [mv, invol]⟩
    unfold SameOrbit
    rw [eq]
  have h0 : mv 0 = M.move 2 := by simp [mv, σ]
  have h2 : mv 2 = M.move 0 := by simp [mv, σ]
  have h1 : mv 1 = M.move 1 := congrArg M.move (show σ 1 = 1 by unfold σ; decide)
  let D : FlagMap e := {
    move := mv
    involutive := fun i => M.involutive (σ i)
    noFixedPoint := fun i => M.noFixedPoint (σ i)
    commute := fun a => by rw [h0, h2, M.commute]
    edgeOrbitSizeFour := fun a => by rw [h0, h2, ← M.commute]; exact M.edgeOrbitSizeFour a
    connected := fun a b => (orbit Finset.univ Finset.univ (by simp) a b).mpr (M.connected a b) }
  refine ⟨D, h0, h2, h1, orbit {0, 1} {1, 2} (by unfold σ; decide),
    orbit {1, 2} {0, 1} (by unfold σ; decide), ?_⟩
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, fun i a => ?_⟩
    have h : s (M.move (σ (σ i)) a) ≠ s a := hs (σ i) a
    rwa [invol] at h
  · rintro ⟨s, hs⟩
    exact ⟨s, fun i a => hs (σ i) a⟩

-- Imported twist, cornerSwap and edgeSwap from the parent and its ancestor.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/arxiv-2008.00573.R1.H2.R1.lean#L90-L324 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/arxiv-2008.00573.R1.H2.R1.H2.R1.lean#L169-L680 (via LTS Wiki)
/-- Induct on the number of edges. For the selected child the labelled face
counts carry all earlier marks, as well as a fresh pair of leaf flags. -/
lemma descend : H1 → H2 → H3 →
    let P := fun {e m : ℕ} (M : FlagMap e) (t r : Fin m → ℕ) =>
      ∃ f : Flag e → Fin m, (∀ a b, f a = f b ↔ SameOrbit M.move {0, 1} a b) ∧
        (∀ j, {a | f a = j}.ncard = 2 * t j) ∧
        ∀ j, {a | f a = j ∧ M.move 1 a = M.move 2 a}.ncard = r j
    ∀ (e : ℕ) {n m : ℕ} (M : FlagMap e) (d : Fin n → ℕ) (t r : Fin m → ℕ),
      0 < e → n + m ≤ e + 1 → HasDegrees M d t → P M t r → IsOrientable M →
      ∃ N : FlagMap e, HasDegrees N d t ∧ P N t r ∧ ¬ IsOrientable N := by
  intro splitMap base splice P e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro n m M d t r he hχ hd hr ho
    by_cases h : ∀ x, M.move 1 x ≠ M.move 2 x →
        M.move 1 (M.move 0 x) ≠ M.move 2 (M.move 0 x) →
        Relation.ReflTransGen (fun a b => ∃ i, M.move i a = b ∧
          ¬ (i = 0 ∧ (a = x ∨ a = M.move 0 x ∨ a = M.move 2 x ∨
            a = M.move 0 (M.move 2 x)))) x (M.move 0 x)
    · by_cases identical : ∃ N : FlagMap e,
          (∀ a b, SameOrbit N.move {1, 2} a b ↔ SameOrbit M.move {1, 2} a b) ∧
          (∀ a b, SameOrbit N.move {0, 1} a b ↔ SameOrbit M.move {0, 1} a b) ∧ ¬ IsOrientable N
      · obtain ⟨N, hv, hf, hno⟩ := identical
        obtain ⟨vertex, face, hvv, hff, hvd, hft⟩ := hd
        obtain ⟨f, hf', ht, hl⟩ := hr
        refine ⟨N, ⟨vertex, face, fun a b => (hvv a b).trans (hv a b).symm,
          fun a b => (hff a b).trans (hf a b).symm, hvd, hft⟩,
          ⟨f, fun a b => (hf' a b).trans (hf a b).symm, ht, ?_⟩, hno⟩
        intro j
        have hleaf (a : Flag e) : N.move 1 a = N.move 2 a ↔ M.move 1 a = M.move 2 a :=
          ⟨leaf_of_same_vertex N M (fun c d => (hv c d).symm) a, leaf_of_same_vertex M N hv a⟩
        simp only [hleaf]
        exact hl j
      · obtain ⟨s, hs⟩ := ho
        apply base M d t r s he hχ hd hr hs
        · intro x hx hy hf
          exact identical (OMA.R_arxiv_2008_00573_R1_H2_R1.twist M x hf ⟨s, hs⟩ (h x hx hy))
        · intro a b hab hc hv hf hcut
          exact identical
            (OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1.cornerSwap M s hs a b hab hc hv hf hcut)
        · intro x y hxy hc hf hg hn hcut
          exact identical
            (OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1.edgeSwap M s hs x y hxy hc hf hg hn hcut)
        · obtain ⟨D, h0, h2, h1, hf, hdv, _⟩ := dual M
          have hsD : ∀ i a, s (D.move i a) ≠ s a := by
            intro i a
            fin_cases i
            · change s (D.move 0 a) ≠ s a
              rw [h0]
              exact hs 2 a
            · change s (D.move 1 a) ≠ s a
              rw [h1]
              exact hs 1 a
            · change s (D.move 2 a) ≠ s a
              rw [h2]
              exact hs 0 a
          have impossible : ¬ ∃ B : FlagMap e,
              (∀ a b, SameOrbit B.move {1, 2} a b ↔ SameOrbit D.move {1, 2} a b) ∧
              (∀ a b, SameOrbit B.move {0, 1} a b ↔ SameOrbit D.move {0, 1} a b) ∧
              ¬ IsOrientable B := by
            rintro ⟨B, hBV, hBF, hBO⟩
            obtain ⟨N, _, _, _, hNF, hNV, hNO⟩ := dual B
            exact identical ⟨N, fun a b => (hNV a b).trans ((hBF a b).trans (hf a b)),
              fun a b => (hNF a b).trans ((hBV a b).trans (hdv a b)), fun h => hBO (hNO.mp h)⟩
          refine ⟨D, h0, h1, h2, ?_, ?_⟩
          · intro x y hxy hc ha hb hn hcut
            exact impossible
              (OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1.edgeSwap D s hsD x y hxy hc ha hb hn hcut)
          · intro x ha hcut
            exact impossible (OMA.R_arxiv_2008_00573_R1_H2_R1.twist D x ha ⟨s, hsD⟩ hcut)
    obtain ⟨x, hn⟩ := not_forall.mp h
    obtain ⟨hx, hn⟩ := not_imp.mp hn
    obtain ⟨hy, hn⟩ := not_imp.mp hn
    obtain ⟨A, hxA, hyA, hcut⟩ := shore M x hn
    obtain ⟨l, k, u, v, b, c, a, z, p, q, D, E, T, U, W, Z, f, g, L, R,
        hl, hk, hsum, rfl, rfl, rfl, hDL, hPL, hDR, hPR, hL, hR⟩ :=
      splitMap M d t r hd hr ho x hx hy A hxA hyA hcut
    have hV : n = u + v := by simpa using Fintype.card_congr f
    have hF : m = b + c + 1 := by simpa using Fintype.card_congr g
    by_cases hleft : (u + 1) + (b + 1) ≤ l + 1
    · obtain ⟨L', hDL', hPL', hL'⟩ := ih l (by omega) L _ _ _ (by omega) hleft hDL hPL hL
      exact splice a z p q D E T U W Z f g L' R hl hk hsum hDL' hPL' hDR hPR (.inl hL')
    · have hright : (v + 1) + (c + 1) ≤ k + 1 := by omega
      obtain ⟨R', hDR', hPR', hR'⟩ := ih k (by omega) R _ _ _ (by omega) hright hDR hPR hR
      exact splice a z p q D E T U W Z f g L R' hl hk hsum hDL hPL hDR' hPR' (.inr hR')

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ e n m hn hm d t _ _ _ _ hχ M s hd hs _ _ _ _ _
  obtain ⟨_, f, _, hf, _, ht⟩ := id hd
  let r := fun j => {a | f a = j ∧ M.move 1 a = M.move 2 a}.ncard
  obtain ⟨N, hN, _, ho⟩ := descend h₁ h₂ h₃ e M d t r (by omega) (by omega) hd
    ⟨f, hf, ht, fun _ => rfl⟩ ⟨s, hs⟩
  exact ⟨N, hN, ho⟩

end OMA.R_arxiv_2008_00573_R1_H2_R1_H2_R1_H2_R1
