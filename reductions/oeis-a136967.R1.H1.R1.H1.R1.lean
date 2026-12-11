import OMAReductions.R_oeis_a136967_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Reduction oeis-a136967.R1.H1.R1.H1.R1 of step oeis-a136967.R1.H1.R1.H1
-- Credit: @MMexicann

namespace OMA.R_oeis_a136967_R1_H1_R1_H1_R1

open OMA.S_oeis_a136967

-- Real leading-digit restriction, independent of the suffix.
def H1 : Prop := ∀ x : ℕ, 10^10 ≤ x → UsesDigits x → UsesDigits (x^2) →
    ∃ e : ℕ, x / 10^e = 11141

-- Remove 41111 and its square suffix. The next three digits are forced.
def H2 : Prop := ∀ t : ℕ, UsesDigits t → UsesDigits (100000*t^2+82222*t+16901) →
    10^11 ≤ t ∧ t % 1000 = 411

-- A two-block test. B is a possible low block of the root and C is the next
-- square block. They determine the high root A uniquely by modular inversion.
-- The output to test is the unused high part of the square.
def H3 : Prop := ∀ m : ℕ, 9 ≤ m → let M := 10^m
    ∀ B C : ℕ, B < M → B % 100000000 = 41141111 → UsesDigits B →
      UsesDigits (B^2 % M) → C < M → UsesDigits C →
      ∀ r : ℕ, r*B % M = 1 →
      let Q := B^2/M
      let A := (r * (C + M - Q) % M) / 2
      M ≤ 200*(A+1) → (2*A*B+Q)%M = C →
      (∃ e : ℕ, A / 10^e = 11141) → UsesDigits A →
      ¬ UsesDigits (A^2 + (2*A*B + Q)/M)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136967.R1.H2.R1.lean#L23-L28 (via LTS Wiki)
lemma strip_high {n : ℕ} (good : UsesDigits n) (depth : ℕ) : UsesDigits (n/10^depth) := by
  induction depth with
  | zero => simpa using good
  | succ depth ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (OMA.R_oeis_a136967_R1.strip_one ih).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a136863.R1.H1.R1.H3.R2.lean#L87-L99 (via LTS Wiki)
lemma strip_low {n : ℕ} (h : UsesDigits n) (s : ℕ) :
    UsesDigits (n % 10 ^ s) := by
  let L := (Nat.digits 10 n).take s
  have hL : Nat.digits 10 (Nat.ofDigits 10 L) = L := by
    refine Nat.digits_ofDigits 10 (by decide) L
      (fun _ hm => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hm)) ?_
    intro hne heq
    have hh := h _ (List.mem_of_mem_take (show L.getLast hne ∈ (Nat.digits 10 n).take s from
      List.getLast_mem hne))
    rw [heq] at hh
    simp at hh
  intro d hd
  rw [Nat.self_mod_pow_eq_ofDigits_take s n (by decide : 2 ≤ 10), hL] at hd
  exact h d (List.mem_of_mem_take hd)

-- Choose the smallest decimal power M with 2*k < M^2, so 2*A < M.
lemma choose_width {k : ℕ} (hk : 10^16 ≤ k) :
    ∃ m : ℕ, 9 ≤ m ∧ 2*k < (10^m)^2 ∧ (10^m)^2 ≤ 200*k := by
  let P (i : ℕ) := 2*k < (10^i)^2
  have hex : ∃ i, P i := by
    refine ⟨2*k, ?_⟩
    have hh := Nat.lt_two_pow_self (n := 2*k)
    exact hh.trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) _).trans
      (show 10^(2*k) ≤ (10^(2*k))^2 by
        have := Nat.pow_pos (by decide : 0 < 10) (n := 2*k)
        nlinarith))
  let _ : DecidablePred P := fun i => Nat.decLt _ _
  let m := Nat.find hex
  have hm : 2*k < (10^m)^2 := Nat.find_spec hex
  have hlo : 9 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ 8 by omega)) 2
    omega
  refine ⟨m, hlo, hm, ?_⟩
  have prev : ¬ 2*k < (10^(m-1))^2 := Nat.find_min hex (show m-1 < m by omega)
  rw [show (10:ℕ)^m = 10^(m-1)*10 by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)],
    mul_pow]
  omega

-- Three consecutive quotient and remainder identities, including the carry.
lemma square_blocks {M A B : ℕ} (hm : 0 < M) :
    let k := M*A+B
    let L := 2*A*B+B^2/M
    k^2 % M = B^2 % M ∧ k^2 / M = M*A^2+L ∧
    (k^2/M)%M = L%M ∧ k^2/M/M = A^2+L/M := by
  intro k L
  have hs : k^2 = B^2 + M*(M*A^2+2*A*B) := by dsimp [k]; ring
  have hd : k^2/M = M*A^2 + L := by
    rw [hs, Nat.add_mul_div_left _ _ hm]
    dsimp [L]
    omega
  refine ⟨by rw [hs, Nat.add_mul_mod_self_left], hd, ?_, ?_⟩
  · rw [hd, Nat.mul_add_mod]
  · rw [hd, Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.add_comm]


-- Each inverse of the low block recovers the same high block.
lemma decode_of_inv {M A B r : ℕ} (hm : 1 < M) (ha : 2*A < M) (hb : B < M)
    (hr : r*B % M = 1) :
    let Q := B^2/M
    let C := (2*A*B+Q)%M
    (r * (C + M - Q) % M) / 2 = A := by
  intro Q C
  have hQ : Q < M := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr
    rw [pow_two]
    exact Nat.mul_self_lt_mul_self hb
  have hc : C + M - Q ≡ 2*A*B [MOD M] := by
    apply Nat.ModEq.add_right_cancel' Q
    rw [Nat.sub_add_cancel (by omega : Q ≤ C + M)]
    show (C+M)%M = (2*A*B+Q)%M
    rw [Nat.add_mod_right]
    exact Nat.mod_mod _ _
  have hr' : r*B ≡ 1 [MOD M] := by
    show r*B % M = 1 % M
    rw [hr, Nat.mod_eq_of_lt hm]
  have h := hc.mul_left r
  rw [Nat.mul_left_comm r (2*A)] at h
  have he := h.trans (hr'.mul_left (2*A))
  rw [Nat.mul_one] at he
  change r * (C + M - Q) % M = 2*A % M at he
  rw [Nat.mod_eq_of_lt ha] at he
  rw [he]
  omega

lemma decode {M A B : ℕ} (hm : 1 < M) (ha : 2*A < M) (hb : B < M)
    (hcop : Nat.Coprime B M) :
    let Q := B^2/M
    let C := (2*A*B+Q)%M
    ∃ r : ℕ, r*B % M = 1 ∧ (r * (C + M - Q) % M) / 2 = A := by
  obtain ⟨k, hkB, hkM⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨r, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hkB
  change B*r % M = 1 % M at hkM
  rw [Nat.mul_comm B r, Nat.mod_eq_of_lt hm] at hkM
  exact ⟨r, hkM, decode_of_inv hm ha hb hkM⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a136967_R1_H1_R1.H1 := by
  intro leading tail block k _ hk good sq _
  let t := k/100000
  have hk' : k = 100000*t+41111 := by
    have := Nat.div_add_mod k 100000
    dsimp [t]
    omega
  have ht : UsesDigits t := strip_high good 5
  have hsq : UsesDigits (100000*t^2+82222*t+16901) := by
    have h := strip_high sq 5
    change UsesDigits (k^2/100000) at h
    rw [show k^2 = 14321+100000*(100000*t^2+82222*t+16901) by rw [hk']; ring,
      Nat.add_mul_div_left _ _ (by decide : 0<100000),
      show 14321/100000 = (0:ℕ) by decide, Nat.zero_add] at h
    exact h
  obtain ⟨ht1, ht2⟩ := tail t ht hsq
  have hk16 : 10^16 ≤ k := by omega
  have hk8 : k % 100000000 = 41141111 := by omega
  obtain ⟨m,hm,h2,h200⟩ := choose_width hk16
  let M := 10^m
  let A := k/M
  let B := k%M
  have hm0 : 10^9 ≤ M := Nat.pow_le_pow_right (by decide) hm
  have hm1 : 0 < M := by omega
  have hb : B < M := Nat.mod_lt _ hm1
  have hdec : k = M*A+B := (Nat.div_add_mod k M).symm
  change 2*k < M^2 at h2
  change M^2 ≤ 200*k at h200
  have ha : 2*A < M := by
    apply Nat.lt_of_mul_lt_mul_left (a := M)
    nlinarith only [h2, hdec, Nat.zero_le B]
  have hbound : M ≤ 200*(A+1) := by
    apply Nat.le_of_mul_le_mul_left _ hm1
    nlinarith only [hdec, h200, hb]
  have hB8 : B % 100000000 = 41141111 := by
    have hd : 100000000 ∣ M := pow_dvd_pow 10 (show 8 ≤ m by omega)
    exact (Nat.mod_mod_of_dvd k hd).trans hk8
  have hp : B % 10 = 1 := by omega
  have hcop : B.Coprime M := by
    have hc : B.Coprime 10 := by
      rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, hp]
      decide
    exact hc.pow_right m
  obtain ⟨e,he⟩ := leading k (by omega) good sq
  have hme : m ≤ e := by
    by_contra! h
    have hh : A ≤ k/10^e := Nat.div_le_div_left
      (Nat.pow_le_pow_right (by decide : 0 < 10) h.le) (by positivity)
    omega
  have headA : ∃ f : ℕ, A/10^f = 11141 := by
    refine ⟨e-m, ?_⟩
    dsimp [A,M]
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hme, he]
  let C := (2*A*B+B^2/M)%M
  obtain ⟨low,_,mid,high⟩ := square_blocks (A := A) (B := B) hm1
  have hlow : UsesDigits (B^2%M) := by
    rw [← low, ← hdec]
    exact strip_low sq m
  have hmid : UsesDigits C := by
    dsimp [C]
    rw [← mid, ← hdec]
    exact strip_low (strip_high sq m) m
  have hhigh : UsesDigits (A^2 + (2*A*B+B^2/M)/M) := by
    rw [← high, ← hdec]
    exact strip_high (strip_high sq m) m
  obtain ⟨r, hr, hrA⟩ := decode (by omega) ha hb hcop
  have test := block m hm B C hb hB8 (strip_low good m) hlow
    (Nat.mod_lt _ hm1) hmid r hr
  change r * (C + M - B^2/M) % M / 2 = A at hrA
  dsimp only at test
  rw [hrA] at test
  exact test hbound rfl headA (strip_high good m) hhigh

end OMA.R_oeis_a136967_R1_H1_R1_H1_R1
