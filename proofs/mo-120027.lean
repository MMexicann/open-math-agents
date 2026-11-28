import OMAStatements.S_mo_120027

/-! A high-indegree vertex under the degree assumption supports both a
closed walk of length two and one of length three. Balanced bipartite
adjacency attains the sharp odd-length bound. -/

open OMA.S_mo_120027

private noncomputable def indegree {n : ℕ} (adj : Fin n → Fin n → Prop) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => adj w v).card

private lemma high_indegree {n d : ℕ} (hn : 0 < n) (adj : Fin n → Fin n → Prop)
    (hout : ∀ v, d ≤ outdegree adj v) : ∃ v, d ≤ indegree adj v := by
  classical
  have he : ∑ v, outdegree adj v = ∑ v, indegree adj v := by
    simp only [outdegree, indegree, Finset.card_filter]
    exact Finset.sum_comm
  by_contra! h
  have hr : (∑ v : Fin n, indegree adj v) < ∑ _v : Fin n, d :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun v _ => h v
  have hl : (∑ _v : Fin n, d) ≤ ∑ v : Fin n, outdegree adj v :=
    Finset.sum_le_sum fun v _ => hout v
  exact (hr.trans_le (he ▸ hl)).false

private lemma common_neighbor {n d : ℕ} (adj : Fin n → Fin n → Prop)
    {u v : Fin n} (hd : n / 2 < d) (hu : d ≤ outdegree adj u) (hv : d ≤ indegree adj v) :
    ∃ w, adj u w ∧ adj w v := by
  classical
  by_contra! h
  let O := Finset.univ.filter (adj u)
  let I := Finset.univ.filter fun w => adj w v
  have hOI : Disjoint O I := Finset.disjoint_left.mpr fun w hO hI =>
    h w (Finset.mem_filter.mp hO).2 (Finset.mem_filter.mp hI).2
  have hb := Finset.card_le_univ (O ∪ I)
  rw [Finset.card_union_of_disjoint hOI, Fintype.card_fin] at hb
  change d ≤ O.card at hu
  change d ≤ I.card at hv
  omega

private lemma walk_extend {n : ℕ} {adj : Fin n → Fin n → Prop} {u v w : Fin n}
    (huv : adj u v) (hvu : adj v u) (hvw : adj v w) (hwu : adj w u) (k : ℕ) :
    Walk adj u u (2 * k + 3) := by
  induction k with
  | zero => exact .step huv (.step hvw (.step hwu (.nil u)))
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = (2 * k + 3) + 1 + 1 by omega]
    exact .step huv (.step hvu ih)

private lemma walk_colors {n : ℕ} (c : Fin n → Bool) {u v : Fin n} {k : ℕ}
    (h : Walk (fun x y => c x ≠ c y) u v k) :
    c u = if k % 2 = 0 then c v else !c v := by
  induction h with
  | nil _ => simp
  | @step u v w k h₁ _ ih =>
      have huv : c u = !c v := Bool.eq_not_of_ne h₁
      by_cases he : k % 2 = 0
      · have hn : (k + 1) % 2 ≠ 0 := by omega
        simp [he] at ih
        simp [hn, huv, ih]
      · have hn : (k + 1) % 2 = 0 := by omega
        simp [he] at ih
        simp [hn, huv, ih]

private def color {n : ℕ} (v : Fin n) : Bool := decide (v.val < n / 2)

private lemma bipartite_degree {n : ℕ} (v : Fin n) :
    n / 2 ≤ outdegree (fun x y : Fin n => color x ≠ color y) v := by
  classical
  let s := if v.val < n / 2 then n / 2 else 0
  let f (i : Fin (n / 2)) : Fin n := ⟨s + i.val, by
    have hi := i.isLt
    dsimp [s]
    split_ifs <;> omega⟩
  have hf : Function.Injective f := by
    intro i j ij
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val ij)
  have hh : Set.MapsTo f (↑(Finset.univ : Finset (Fin (n / 2))))
      (↑(Finset.univ.filter fun w : Fin n => color v ≠ color w)) := by
    intro i _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hi := i.isLt
    by_cases hv : v.val < n / 2 <;> simp [color, f, s, hv]
  simpa [outdegree] using Finset.card_le_card_of_injOn f hh hf.injOn


private lemma walk_even {n : ℕ} {adj : Fin n → Fin n → Prop} {u v : Fin n}
    (huv : adj u v) (hvu : adj v u) (k : ℕ) : Walk adj u u (2 * k) := by
  induction k with
  | zero => exact .nil u
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact .step huv (.step hvu ih)

private lemma bound_half {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (h : FeasibleOutdegree n m d) : d ≤ n / 2 := by
  obtain ⟨adj, _, hNo, hOut⟩ := h
  by_contra! hd
  obtain ⟨u, hu⟩ := high_indegree hn adj hOut
  obtain ⟨v, huv, hvu⟩ := common_neighbor adj hd (hOut u) hu
  by_cases he : m % 2 = 0
  · have he' : m = 2 * (m / 2) := by omega
    exact hNo u (he'.symm ▸ walk_even huv hvu (m / 2))
  · obtain ⟨w, hvw, hwu⟩ := common_neighbor adj hd (hOut v) hu
    have he' : m = 2 * (m / 2 - 1) + 3 := by omega
    exact hNo u (he'.symm ▸ walk_extend huv hvu hvw hwu (m / 2 - 1))

private lemma bound_loopless {n d : ℕ} (hn : 0 < n) (h : FeasibleOutdegree n 1 d) :
    d < n := by
  classical
  obtain ⟨adj, hLoop, _, hOut⟩ := h
  let v : Fin n := ⟨0, hn⟩
  have hcard : outdegree adj v ≤ (Finset.univ.erase v).card := by
    apply Finset.card_le_card
    intro w hw
    have ha : adj v w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_erase.mpr ⟨fun h => hLoop v (h ▸ ha), Finset.mem_univ _⟩
  have hr : (Finset.univ.erase v).card = n - 1 := by simp
  have hd := (hOut v).trans hcard
  omega

theorem OMA.solution : type_of% @OMA.S_mo_120027.main := by
  constructor
  · intro n m d hn hm h
    by_cases h1 : m = 1
    · subst m
      simpa using bound_loopless hn h
    · have hd := bound_half hn (by omega : 2 ≤ m) h
      by_cases hzero : d = 0
      · subst d
        simpa using Nat.mul_pos hm hn
      · calc
          d * (2 * m - 1) < d * (2 * m) :=
            Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hzero)
          _ = m * (2 * d) := by ring
          _ ≤ m * n := Nat.mul_le_mul_left _ (by omega)
  · intro n m hn hm hmOdd
    refine ⟨?_, fun d hd => bound_half hn (by omega) hd⟩
    refine ⟨(fun x y : Fin n => color x ≠ color y), (fun _ h => h rfl), ?_, bipartite_degree⟩
    intro v h
    have hh := walk_colors color h
    have he : m % 2 ≠ 0 := by obtain ⟨j, hj⟩ := hmOdd; omega
    cases hCol : color v <;> simp [he, hCol] at hh
