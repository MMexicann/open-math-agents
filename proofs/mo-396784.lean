import OMAStatements.S_mo_396784

/-!
Credit: @MMexicann
Source: https://mathoverflow.net/questions/396784

The key obstruction is related to Theorem 1.1 of Gitik and Shelah,
Forcings with ideals and simple forcing notions, https://shelah.logic.at/files/95709/357.pdf
and Corollary 2 of Frankiewicz and Szczepaniak, Remarks on quotient algebras,
https://www.impan.pl/~szczep/papers/RemQuotAlg.pdf.
We supply an elementary proof for this application, including the obstruction itself.

Proof outline. The dual ideal is countably dense by maximality and the countable
topological basis. Project a positive part to the first size at which additivity
fails. On this new domain, call a set thin if every generator has a refinement
modulo the ideal which is genuinely disjoint from that set. A two-variable
argument reflects positive graphs to bounded pieces which cannot be covered
by countably many thin sets. On the other hand, we can construct more maps
than there are points, pairwise agreeing only on small sets. After deleting
small exceptional sets, all these agreements are thin. Many reflected graphs
share one bound, so countable density and additivity on bounded domains yield
a non-thin agreement, a contradiction.
-/

namespace NM396784

open Set Function Cardinal OMA.S_mo_396784

structure Base {D : Type} (I : Set D → Prop) : Prop where
  zero : I ∅
  proper : ¬ I Set.univ
  mono : ∀ {s t : Set D}, s ⊆ t → I t → I s
  union : ∀ {s t : Set D}, I s → I t → I (s ∪ t)
  seq : ∀ s : ℕ → Set D, (∀ n, I (s n)) → I (⋃ n, s n)
  point : ∀ x : D, I {x}
  dense : ∃ U : ℕ → Set D, (∀ n, ¬ I (U n)) ∧ ∀ s, ¬ I s → ∃ n, I (U n \ s)

variable {D : Type} {I : Set D → Prop}

lemma Base.piece (B : Base I) (s : ℕ → Set D) {t : Set D}
    (ht : ¬ I t) (h : ∀ x ∈ t, ∃ n, x ∈ s n) : ∃ n, ¬ I (s n) := by
  by_contra! h'
  exact ht (B.mono (fun x hx => mem_iUnion.mpr (h x hx)) (B.seq s h'))

lemma Base.exists_mem (B : Base I) {s : Set D} (h : ¬ I s) : s.Nonempty := by
  by_contra hh
  exact h (Set.not_nonempty_iff_eq_empty.mp hh ▸ B.zero)

lemma Base.diff (B : Base I) {s t : Set D} (hs : ¬ I s) (ht : I t) : ¬ I (s \ t) := by
  intro hi
  apply hs
  refine B.mono ?_ (B.union hi ht)
  intro x hx
  by_cases h : x ∈ t
  · exact Or.inr h
  · exact Or.inl ⟨hx, h⟩

/-- Countable density without insisting on a tree ordering of the generators. -/
structure Basis (I : Set D → Prop) (U : ℕ → Set D) : Prop where
  large : ∀ n, ¬ I (U n)
  below : ∀ s, ¬ I s → ∃ n, I (U n \ s)

variable {U : ℕ → Set D}

def Thin (I : Set D → Prop) (U : ℕ → Set D) (s : Set D) : Prop :=
  ∀ n, ∃ m, I (U m \ U n) ∧ ∀ y ∈ s, y ∉ U m

def Rare (I : Set D → Prop) (U : ℕ → Set D) (s : Set D) : Prop :=
  ∃ t : ℕ → Set D, (∀ n, Thin I U (t n)) ∧ ∀ x ∈ s, ∃ n, x ∈ t n

lemma thin_small (B : Base I) (H : Basis I U) {s : Set D} (hs : Thin I U s) : I s := by
  by_contra he
  obtain ⟨n, hn⟩ := H.below s he
  obtain ⟨m, hm, hd⟩ := hs n
  apply H.large m
  refine B.mono ?_ (B.union hm hn)
  intro y hy
  by_cases h : y ∈ U n
  · exact Or.inr ⟨h, fun h' => hd y h' hy⟩
  · exact Or.inl ⟨hy, h⟩


/-- If all sections are thin, the points whose vertical sections are positive
are small. No measurability assumptions on the relation are necessary. -/
lemma swap_small (B : Base I) (H : Basis I U) (t : D → Set D)
    (ht : ∀ x, Thin I U (t x)) : I {y | ¬ I {x | y ∈ t x}} := by
  let T (p : ℕ) := {y | I (U p \ {x | y ∈ t x})}
  by_contra he
  obtain ⟨p, hp⟩ := B.piece T he (fun y hy => H.below _ hy)
  apply hp
  apply thin_small B H
  intro n
  let V (m : ℕ) := {x | x ∈ U p ∧ I (U m \ U n) ∧ ∀ y ∈ t x, y ∉ U m}
  obtain ⟨m, hm⟩ := B.piece V (H.large p) (by
    intro x hx
    obtain ⟨m, hh⟩ := ht x n
    exact ⟨m, hx, hh⟩)
  obtain ⟨x, hx⟩ := B.exists_mem hm
  refine ⟨m, hx.2.1, ?_⟩
  intro y hy hy'
  apply hm
  apply B.mono _ (show I (U p \ {x | y ∈ t x}) from hy)
  exact fun z hz => ⟨hz.1, fun h => hz.2.2 y h hy'⟩

/-- A positive set reflects to a bounded piece of every graph. -/
lemma reflect_graph [LinearOrder D] (B : Base I) (H : Basis I U)
    (hi : ∀ x : D, I (Iic x)) (s : Set D) (hs : ¬ I s) (f : D → D) :
    ∃ b, ¬ Rare I U {y | y ∈ s ∧ y < b ∧ f y < b} := by
  by_contra! h
  choose t ht hc using (show ∀ b, ∃ t : ℕ → Set D, (∀ n, Thin I U (t n)) ∧
      ∀ y ∈ {y | y ∈ s ∧ y < b ∧ f y < b}, ∃ n, y ∈ t n from h)
  let V (n : ℕ) := {y | ¬ I {x | y ∈ t x n}}
  apply hs
  refine B.mono ?_ (B.seq V (fun n => swap_small B H (fun x => t x n) (fun x => ht x n)))
  intro y hy
  apply mem_iUnion.mpr
  apply B.piece (fun n => {x | y ∈ t x n})
    (B.diff B.proper (B.union (hi y) (hi (f y))))
  intro x hx
  exact hc x y ⟨hy, lt_of_not_ge (fun h => hx.2 (Or.inl h)),
    lt_of_not_ge (fun h => hx.2 (Or.inr h))⟩

/-- On the regular part of a function all decisions about output bits made by
a basis set modulo the ideal are valid pointwise. -/
def Reg (I : Set D → Prop) (U : ℕ → Set D) (c : D ↪ X) (f : D → D) :=
  {x | ∀ n k (a : Bool), I (U n \ {y | c (f y) k = a}) → x ∈ U n → c (f x) k = a}

lemma reg_large (B : Base I) (U : ℕ → Set D) (c : D ↪ X) (f : D → D) :
    ¬ I (Reg I U c f) := by
  classical
  intro h
  let E (n k : ℕ) (a : Bool) := U n \ {y | c (f y) k = a}
  let T (n k : ℕ) (a : Bool) := if I (E n k a) then E n k a else ∅
  have ht (n k : ℕ) (a : Bool) : I (T n k a) := by
    unfold T
    split
    · assumption
    · exact B.zero
  apply B.proper
  refine B.mono ?_ (B.union h (B.seq (fun n => ⋃ k, T n k false ∪ T n k true)
    (fun n => B.seq _ (fun k => B.union (ht n k false) (ht n k true)))))
  intro x _
  refine or_iff_not_imp_right.mpr ?_
  intro hx n k a ha hn
  by_contra he
  apply hx
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨k, ?_⟩⟩
  have hm : x ∈ T n k a := by
    rw [show T n k a = E n k a from ite_eq_left ha]
    exact ⟨hn, he⟩
  cases a
  · exact Or.inl hm
  · exact Or.inr hm

lemma reg_agree_thin (B : Base I) (H : Basis I U) (c : D ↪ X) (f g : D → D)
    (hfg : I {x | f x = g x}) {s : Set D}
    (hs : ∀ y ∈ s, y ∈ Reg I U c f ∧ y ∈ Reg I U c g ∧ f y = g y) : Thin I U s := by
  intro n
  let T (k : ℕ) (a b : Bool) := {x | x ∈ U n ∧ c (f x) k = a ∧ c (g x) k = b}
  have h : ∃ k a b, a ≠ b ∧ ¬ I (T k a b) := by
    by_contra! h
    apply B.diff (H.large n) hfg
    refine B.mono ?_ (B.seq (fun k => T k false true ∪ T k true false)
      (fun k => B.union (h k false true (by decide)) (h k true false (by decide))))
    intro x hx
    apply mem_iUnion.mpr
    by_contra! hn
    apply hx.2
    apply c.injective
    funext k
    have hh := hn k
    have hu := hx.1
    change x ∉ T k false true ∪ T k true false at hh
    simp only [T, mem_union, mem_ofPred_eq, hu, true_and] at hh
    cases hf : c (f x) k <;> cases hg : c (g x) k <;> simp_all
  obtain ⟨k, a, b, hab, ht⟩ := h
  obtain ⟨m, hm⟩ := H.below _ ht
  refine ⟨m, B.mono (t := U m \ T k a b) (fun x hx => ⟨hx.1, fun h => hx.2 h.1⟩) hm, ?_⟩
  intro x hx hxm
  obtain ⟨hf, hg, he⟩ := hs x hx
  have h1 := hf m k a (B.mono (t := U m \ T k a b) (fun y h => ⟨h.1, fun h' => h.2 h'.2.1⟩) hm) hxm
  have h2 := hg m k b (B.mono (t := U m \ T k a b) (fun y h => ⟨h.1, fun h' => h.2 h'.2.2⟩) hm) hxm
  rw [he, h2] at h1
  exact hab h1.symm

/-- Zorn plus diagonalization gives a family of size strictly larger than D. -/
lemma many_maps [LinearOrder D] (B : Base I)
    (hs : ∀ d : D, #(Iio d) < #D) (hi : ∀ d : D, I (Iic d)) :
    ∃ F : Set (D → D), #D < #F ∧ F.Pairwise (fun f g => I {x | f x = g x}) := by
  let R (f g : D → D) := I {x | f x = g x}
  let S := {F : Set (D → D) | F.Pairwise R}
  obtain ⟨F, hF, hm⟩ := zorn_subset S (by
    intro C hc hd
    refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro f hf g hg hfg
    obtain ⟨A, ha, hf⟩ := mem_sUnion.mp hf
    obtain ⟨T, ht, hg⟩ := mem_sUnion.mp hg
    obtain ⟨L, hl, hal, htl⟩ := hd.directedOn A ha T ht
    exact (hc hl : L.Pairwise R) (hal hf) (htl hg) hfg)
  refine ⟨F, ?_, hF⟩
  by_contra! h
  obtain ⟨j⟩ := (le_def _ _).mp h
  have far (d : D) : ∃ z : D, ∀ f : F, j f < d → z ≠ f.val d := by
    let T := {f : F // j f < d}
    let k (f : T) : Iio d := ⟨j f.val, f.property⟩
    have hk : Injective k := fun a b hab => Subtype.ext (j.injective (congrArg Subtype.val hab))
    have ht : #T < #D := lt_of_le_of_lt (mk_le_of_injective hk) (hs d)
    by_contra! hall
    apply ht.not_ge
    apply mk_le_of_surjective (f := fun f : T => f.val.val d)
    intro z
    obtain ⟨f, hf, he⟩ := hall z
    exact ⟨⟨f, hf⟩, he.symm⟩
  choose g hg using far
  have H (f : D → D) (hf : f ∈ F) : I {x | g x = f x} :=
    B.mono (fun x hx => le_of_not_gt (fun h => hg x ⟨f, hf⟩ h hx)) (hi (j ⟨f, hf⟩))
  have hins : insert g F ∈ S := by
    apply (show F.Pairwise R from hF).insert
    intro f hf _
    exact ⟨H f hf, B.mono (fun x hx => Eq.symm hx) (H f hf)⟩
  have hgF : g ∈ F := hm hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact B.proper (B.mono (fun _ _ => rfl) (H _ hgF))

lemma many_same [Infinite D] {Y : Type} (h : #D < #Y) (b : Y → D) :
    ∃ i : D ↪ Y, ∃ d, ∀ x, b (i x) = d := by
  classical
  let T (d : D) := {y : Y // b y = d}
  by_cases hh : ∃ d, #D ≤ #(T d)
  · obtain ⟨d, hd⟩ := hh
    obtain ⟨j⟩ := (le_def _ _).mp hd
    exact ⟨⟨fun x => (j x).val, fun _ _ he => j.injective (Subtype.ext he)⟩, d,
      fun x => (j x).property⟩
  push Not at hh
  have he (d : D) : Nonempty (T d ↪ D) := (le_def _ _).mp (hh d).le
  let e (d : D) := (he d).some
  let p (x : Y) := (b x, e (b x) ⟨x, rfl⟩)
  have hp : Injective p := by
    intro x y heq
    have hxy : b x = b y := congrArg Prod.fst heq
    have h1 : e (b x) ⟨x, rfl⟩ = e (b y) ⟨y, rfl⟩ := congrArg Prod.snd heq
    have aux (w : Y) (d : D) (hw : b w = d) : e d ⟨w, hw⟩ = e (b w) ⟨w, rfl⟩ := by
      subst d
      rfl
    have h2 := (aux x (b y) hxy).trans h1
    exact congrArg Subtype.val ((e (b y)).injective h2)
  exfalso
  apply h.not_ge
  have hcard := mk_le_of_injective hp
  simpa only [mk_prod, lift_id, mul_eq_self (aleph0_le_mk D)] using hcard

/-- Points lying in a set too small for even one generator to fit inside modulo the ideal. -/
def Holes (I : Set D → Prop) (U : ℕ → Set D) (s : Set D) :=
  {x | x ∈ s ∧ ¬ ∃ n, I (U n \ s)}

lemma holes_small (B : Base I) (H : Basis I U) (s : Set D) : I (Holes I U s) := by
  by_contra he
  obtain ⟨n, hn⟩ := H.below _ he
  obtain ⟨x, hx⟩ := B.exists_mem he
  apply hx.2
  exact ⟨n, B.mono (t := U n \ Holes I U s) (fun y hy => ⟨hy.1, fun h => hy.2 h.1⟩) hn⟩


/-- For κ-many graphs over the same small rectangle, two have non-thin
agreement on their regular parts. -/
lemma stabilize [LinearOrder D] (B : Base I) (H : Basis I U) (c : D ↪ X) (b : D)
    (ha : ∀ t : Iio b → Set D, (∀ y, I (t y)) → I (⋃ y, t y))
    (f : D → D → D) (hfg : ∀ i j, i ≠ j → I {x | f i x = f j x})
    (hf : ∀ i, ¬ Rare I U {y | y ∈ Reg I U c (f i) ∧ y < b ∧ f i y < b}) : False := by
  let S (i : D) := {y | y ∈ Reg I U c (f i) ∧ y < b ∧ f i y < b}
  let A (y z : D) := {i | y ∈ S i ∧ f i y = z}
  let V (y z : Iio b) := Holes I U (A y z)
  have he : I (⋃ y, ⋃ z, V y z) :=
    ha _ (fun y => ha _ (fun z => holes_small B H _))
  obtain ⟨i, hi⟩ := B.exists_mem (B.diff B.proper he)
  let T (n : ℕ) := {y | y ∈ S i ∧ I (U n \ A y (f i y))}
  apply hf i
  refine ⟨T, ?_, ?_⟩
  · intro n
    let bad (y : Iio b) := {j | y.val ∈ T n ∧ j ∈ U n \ A y (f i y)}
    have hb : ∀ y, I (bad y) := by
      intro y
      by_cases hy : y.val ∈ T n
      · exact B.mono (t := U n \ A y (f i y)) (fun j hj => hj.2) hy.2
      · exact B.mono (t := ∅) (fun j hj => (hy hj.1).elim) B.zero
    obtain ⟨j, hj⟩ := B.exists_mem (B.diff (H.large n) (B.union (B.point i) (ha _ hb)))
    have hne : i ≠ j := fun h => hj.2 (Or.inl (show j ∈ ({i} : Set D) from h.symm))
    apply reg_agree_thin B H c (f i) (f j) (hfg i j hne)
    intro y hy
    have hh : j ∈ A y (f i y) := by
      by_contra hn
      apply hj.2
      exact Or.inr (mem_iUnion.mpr ⟨⟨y, hy.1.2.1⟩, hy, hj.1, hn⟩)
    exact ⟨hy.1.1, hh.1.1, hh.2.symm⟩
  · intro y hy
    have e : ∃ n, I (U n \ A y (f i y)) := by
      by_contra hn
      apply hi.2
      exact mem_iUnion.mpr ⟨⟨y, hy.2.1⟩, mem_iUnion.mpr
        ⟨⟨f i y, hy.2.2⟩, ⟨hy, rfl⟩, hn⟩⟩
    obtain ⟨n, hn⟩ := e
    exact ⟨n, hy, hn⟩

lemma no_regular [LinearOrder D] [Infinite D] (B : Base I) (c : D ↪ X)
    (hs : ∀ d : D, #(Iio d) < #D) (hi : ∀ d : D, I (Iic d))
    (ha : ∀ b : D, ∀ t : Iio b → Set D, (∀ y, I (t y)) → I (⋃ y, t y)) : False := by
  obtain ⟨U, hU, hD⟩ := B.dense
  have H : Basis I U := ⟨hU, hD⟩
  obtain ⟨F, hF, hp⟩ := many_maps B hs hi
  choose b hb using (fun g : F => reflect_graph B H hi _ (reg_large B U c g.val) g.val)
  obtain ⟨j, d, hj⟩ := many_same hF b
  apply stabilize B H c d (ha d) (fun i => (j i).val)
  · intro i k h
    exact hp (j i).property (j k).property (fun h' => h (j.injective (Subtype.ext h')))
  · intro i
    have hh := hb (j i)
    rw [hj i] at hh
    exact hh

/-- Countable density descends through a quotient of a positive part.
For each generator discard *all* negligible images, modulo the ideal.
The countable basis lets us use only countably many witnesses. -/
lemma project_basis {Y : Type} (B : Base I) (A : Set D) (hA : ¬ I A) (r : D → Y) :
    ∃ V : ℕ → Set Y, (∀ n, ¬ I (A ∩ r ⁻¹' V n)) ∧ ∀ s, ¬ I (A ∩ r ⁻¹' s) →
      ∃ n, I (A ∩ r ⁻¹' (V n \ s)) := by
  classical
  obtain ⟨U, hU, hD⟩ := B.dense
  let R (n m : ℕ) (s : Set Y) := I (U n ∩ r ⁻¹' s) ∧ I (U m \ (A ∩ r ⁻¹' s))
  have witness (n m : ℕ) : ∃ t : Set Y, I (U n ∩ r ⁻¹' t) ∧
      ((∃ s, R n m s) → I (U m \ (A ∩ r ⁻¹' t))) := by
    by_cases h : ∃ s, R n m s
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, hs.1, fun _ => hs.2⟩
    · exact ⟨∅, by simpa using B.zero, fun he => (h he).elim⟩
  choose t ht hc using witness
  let C (n : ℕ) := (⋃ m, t n m)ᶜ
  let V (n : ℕ) := if I (U n \ A) then C n else Set.univ
  refine ⟨V, ?_, ?_⟩
  · intro n
    by_cases h : I (U n \ A)
    · rw [show V n = C n from ite_eq_left h]
      intro he
      have hh : I (U n ∩ r ⁻¹' ⋃ m, t n m) := by
        rw [preimage_iUnion, inter_iUnion]
        exact B.seq _ (ht n)
      apply hU n
      refine B.mono ?_ (B.union h (B.union he hh))
      intro x hx
      by_cases ha : x ∈ A
      · by_cases hr : r x ∈ ⋃ m, t n m
        · exact Or.inr (Or.inr ⟨hx, hr⟩)
        · exact Or.inr (Or.inl ⟨ha, hr⟩)
      · exact Or.inl ⟨hx, ha⟩
    · rw [show V n = Set.univ from ite_eq_right h]
      simpa using hA
  · intro s hs
    obtain ⟨n, hn⟩ := hD _ hs
    have han : I (U n \ A) :=
      B.mono (t := U n \ (A ∩ r ⁻¹' s)) (fun x hx => ⟨hx.1, fun h => hx.2 h.1⟩) hn
    refine ⟨n, ?_⟩
    rw [show V n = C n from ite_eq_left han]
    by_contra he
    obtain ⟨m, hm⟩ := hD _ he
    have hr : R n m sᶜ := by
      constructor
      · exact B.mono (t := U n \ (A ∩ r ⁻¹' s))
          (fun x hx => ⟨hx.1, fun h => hx.2 h.2⟩) hn
      · exact B.mono (t := U m \ (A ∩ r ⁻¹' (C n \ s)))
          (fun x hx => ⟨hx.1, fun h => hx.2 ⟨h.1, h.2.2⟩⟩) hm
    apply hU m
    refine B.mono ?_ (B.union hm (hc n m ⟨_, hr⟩))
    intro x hx
    by_cases hrx : x ∈ A ∩ r ⁻¹' (C n \ s)
    · exact Or.inr ⟨hx, fun h => hrx.2.1 (mem_iUnion.mpr ⟨m, h.2⟩)⟩
    · exact Or.inl ⟨hx, hrx⟩

lemma project_base {Y : Type} (B : Base I) (A : Set D) (hA : ¬ I A) (r : D → Y)
    (hr : ∀ y, I (A ∩ r ⁻¹' {y})) : Base (fun s => I (A ∩ r ⁻¹' s)) := by
  refine ⟨by simpa using B.zero, by simpa using hA, ?_, ?_, ?_, hr, project_basis B A hA r⟩
  · intro s t h hs
    exact B.mono (Set.inter_subset_inter_right _ (preimage_mono h)) hs
  · intro s t hs ht
    rw [preimage_union, inter_union_distrib_left]
    exact B.union hs ht
  · intro t ht
    rw [preimage_iUnion, inter_iUnion]
    exact B.seq _ ht

lemma Base.infinite_domain (B : Base I) [Nonempty D] : Infinite D := by
  apply not_finite_iff_infinite.mp
  intro h
  obtain ⟨g, hg⟩ := exists_surjective_nat D
  apply B.proper
  refine B.mono ?_ (B.seq (fun n => {g n}) (fun n => B.point _))
  intro x _
  obtain ⟨n, rfl⟩ := hg x
  exact mem_iUnion.mpr ⟨n, rfl⟩

lemma lower_small [LinearOrder D] (B : Base I)
    (ha : ∀ b : D, ∀ t : Iio b → Set D, (∀ y, I (t y)) → I (⋃ y, t y))
    (d : D) : I (Iic d) := by
  refine B.mono ?_ (B.union (B.point d) (ha d (fun y => {y.val}) (fun y => B.point _)))
  intro x hx
  rcases (show x ≤ d from hx).eq_or_lt with he | he
  · exact Or.inl he
  · exact Or.inr (mem_iUnion.mpr ⟨⟨x, he⟩, rfl⟩)

/-- Pass to the least size of a family of small sets with positive union.
The resulting quotient is closed under unions indexed by initial segments. -/
lemma obstruction {J : Set X → Prop} (B : Base J) : False := by
  let W := {S : Set (Set X) | (∀ s ∈ S, J s) ∧ ¬ J (⋃₀ S)}
  let P := Set.range (fun x : X => ({x} : Set X))
  have hP : P ∈ W := by
    constructor
    · rintro _ ⟨x, rfl⟩
      exact B.point _
    · intro he
      exact B.proper (B.mono (t := ⋃₀ P) (fun x _ => mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩) he)
  let K := (fun S : Set (Set X) => #S) '' W
  obtain ⟨κ, ⟨S, hS, hκ⟩, hmin⟩ := wellFounded_lt.has_min K ⟨#P, P, hP, rfl⟩
  let A := ⋃₀ S
  have hA : ¬ J A := hS.2
  let Y := κ.ord.ToType
  have hY : #Y = κ := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp (hY.trans hκ.symm)
  obtain ⟨c⟩ := (le_def Y X).mp (hY.le.trans
    ((le_of_not_gt (hmin #P ⟨P, hP, rfl⟩)).trans mk_range_le))
  obtain ⟨x₀, hx⟩ := B.exists_mem hA
  obtain ⟨s₀, hs₀, _⟩ := mem_sUnion.mp hx
  let y₀ := e.symm ⟨s₀, hs₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have chooseF (x : X) : ∃ y : Y, x ∈ A → x ∈ (e y).val := by
    by_cases h : x ∈ A
    · obtain ⟨s, hs, hh⟩ := mem_sUnion.mp h
      refine ⟨e.symm ⟨s, hs⟩, fun _ => ?_⟩
      rw [e.apply_symm_apply]
      exact hh
    · exact ⟨y₀, fun hh => (h hh).elim⟩
  choose r hr using chooseF
  let I (s : Set Y) := J (A ∩ r ⁻¹' s)
  have HI : Base I := by
    apply project_base B A hA r
    intro y
    refine B.mono ?_ (hS.1 _ (e y).property)
    intro x hx
    have hh := hr x hx.1
    rwa [show r x = y from hx.2] at hh
  have : Infinite Y := HI.infinite_domain
  have hs (d : Y) : #(Iio d) < #Y :=
    mk_Iio_lt d (by rw [hY]; exact (Ordinal.type_toType _).symm)
  have ha (d : Y) (t : Iio d → Set Y) (ht : ∀ y, I (t y)) : I (⋃ y, t y) := by
    let T (y : Iio d) := A ∩ r ⁻¹' t y
    have hh : J (⋃₀ range T) := by
      by_contra he
      have hw : range T ∈ W := by
        refine ⟨?_, he⟩
        rintro _ ⟨y, rfl⟩
        exact ht y
      apply hmin _ ⟨range T, hw, rfl⟩
      exact lt_of_le_of_lt mk_range_le ((hs d).trans_eq hY)
    rw [Set.sUnion_range] at hh
    unfold I
    rw [preimage_iUnion, inter_iUnion]
    exact hh
  exact no_regular HI c hs (lower_small HI ha) ha

/-- Adjoining the complement of a dual-positive set must destroy
nowhere-meagerness, and the obstruction is already seen on a generator. -/
lemma obstruction_open {F : Set (Set X)} (hF : NMFilter F)
    (hmax : ∀ G, NMFilter G → F ⊆ G → G ⊆ F) {A : Set X} (hA : Aᶜ ∉ F) :
    ∃ t ∈ F, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ IsMeagre ((t ∩ Aᶜ) ∩ V) := by
  by_contra! h
  let G := {s : Set X | ∃ t ∈ F, t ∩ Aᶜ ⊆ s}
  have hFG : F ⊆ G := fun s hs => ⟨s, hs, inter_subset_left⟩
  apply hA
  apply hmax G _ hFG
  · exact ⟨Set.univ, hF.1, inter_subset_right⟩
  refine ⟨hFG hF.1, ?_, ?_, ?_⟩
  · rintro s ⟨u, hu, hus⟩ t ⟨v, hv, hvt⟩
    exact ⟨u ∩ v, hF.2.1 u hu v hv,
      fun x hx => ⟨hus ⟨hx.1.1, hx.2⟩, hvt ⟨hx.1.2, hx.2⟩⟩⟩
  · rintro s ⟨u, hu, hus⟩ t hst
    exact ⟨u, hu, hus.trans hst⟩
  · rintro s ⟨u, hu, hus⟩ V ho hv hm
    apply h u hu V ho hv
    refine IsMeagre.mono ?_ hm
    intro x hx
    exact ⟨hus hx.1, hx.2⟩

lemma small_meagre {F : Set (Set X)} (hF : NMFilter F)
    (hmax : ∀ G, NMFilter G → F ⊆ G → G ⊆ F) {A : Set X} (h : IsMeagre A) : Aᶜ ∈ F := by
  by_contra he
  obtain ⟨t, ht, V, ho, hv, hm⟩ := obstruction_open hF hmax he
  apply hF.2.2.2 t ht V ho hv
  apply (h.union hm).mono
  intro x hx
  by_cases ha : x ∈ A
  · exact Or.inl ha
  · exact Or.inr ⟨⟨hx.1, ha⟩, hx.2⟩

lemma meagre_point (x : X) : IsMeagre ({x} : Set X) := by
  apply IsNowhereDense.isMeagre
  apply isClosed_singleton.isNowhereDense_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have he : y = x := interior_subset hy
  subst y
  obtain ⟨n, hn⟩ := PiNat.exists_disjoint_cylinder isOpen_interior.isClosed_compl
    (notMem_compl_iff.mpr hy)
  have hc := PiNat.update_mem_cylinder x n (!x n)
  have hi : Function.update x n (!x n) ∈ interior ({x} : Set X) :=
    notMem_compl_iff.mp (fun h => Set.disjoint_left.mp hn h hc)
  have hh : Function.update x n (!x n) = x := interior_subset hi
  have hd := congrFun hh n
  simp at hd

lemma dual_base {F : Set (Set X)} (hF : NMFilter F)
    (hmax : ∀ G, NMFilter G → F ⊆ G → G ⊆ F) (hc : Complete F) :
    Base (fun s => sᶜ ∈ F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun x => small_meagre hF hmax (meagre_point x), ?_⟩
  · simpa using hF.1
  · intro h
    apply hF.2.2.2 _ h Set.univ isOpen_univ Set.univ_nonempty
    simp [IsMeagre.empty]
  · intro s t h ht
    exact hF.2.2.1 _ ht _ (Set.compl_subset_compl.mpr h)
  · intro s t hs ht
    rw [Set.compl_union]
    exact hF.2.1 _ hs _ ht
  · intro s hs
    rw [Set.compl_iUnion]
    exact hc _ hs
  · obtain ⟨B, hb, he, hB⟩ := TopologicalSpace.exists_countable_basis X
    obtain ⟨v, hv, _⟩ := hB.exists_subset_of_mem_open (mem_univ (fun _ : ℕ => true)) isOpen_univ
    have : Nonempty B := ⟨⟨v, hv⟩⟩
    have : Countable B := hb.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat B
    refine ⟨fun n => (g n).val, ?_, ?_⟩
    · intro n hn
      have hv : (g n).val.Nonempty :=
        Set.nonempty_iff_ne_empty.mpr (fun h => he (h ▸ (g n).property))
      apply hF.2.2.2 _ hn _ (hB.isOpen (g n).property) hv
      simp [IsMeagre.empty]
    · intro A hA
      obtain ⟨t, ht, V, ho, ⟨x, hx⟩, hm⟩ := obstruction_open hF hmax hA
      obtain ⟨v, hv, _, hvV⟩ := hB.exists_subset_of_mem_open hx ho
      obtain ⟨n, hn⟩ := hg ⟨v, hv⟩
      refine ⟨n, ?_⟩
      change ((g n).val \ A)ᶜ ∈ F
      rw [hn]
      apply hF.2.2.1 _ (hF.2.1 _ ht _ (small_meagre hF hmax hm))
      intro y hy hy'
      exact hy.2 ⟨⟨hy.1, hy'.2⟩, hvV hy'.1⟩

end NM396784

theorem OMA.solution : type_of% @OMA.S_mo_396784.main := by
  rintro ⟨F, hF, hmax, hc⟩
  exact NM396784.obstruction (NM396784.dual_base hF hmax hc)
