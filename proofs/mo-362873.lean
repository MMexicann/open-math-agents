import OMAStatements.S_mo_362873

-- Shorter proof by @MMexicann.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/mo-362873.lean#L3-L18 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_362873.main := by
  refine fun n => ⟨?_, fun ⟨h3, h6⟩ => ?_⟩
  · rintro ⟨a, b, c, rfl⟩
    have e := ZMod.intCast_mod (a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c) 9
    have := (by decide +kernel : ∀ a b c : ZMod 9, a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 3 ∧
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ≠ 6) a b c
    push_cast at e this
    constructor <;> intro k <;> rw [k] at e
    exacts [this.1 (by simpa using e.symm), this.2 (by simpa using e.symm)]
  · rcases (by omega : n % 3 = 1 ∨ n % 3 = 2 ∨ n % 9 = 0) with h | h | h
    · exact ⟨n/3, n/3, n/3+1, by ring_nf; omega⟩
    · exact ⟨n/3, n/3+1, n/3+1, by ring_nf; omega⟩
    · exact ⟨n/9-1, n/9, n/9+1, by ring_nf; omega⟩
