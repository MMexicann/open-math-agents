import OMAReductions.R_oeis_a230494_R1_H1_R1
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

-- Credit: @MMexicann
-- The descent below is reused from the LTS proof of Fermat's right-triangle theorem.
namespace CongruentNumberOneProof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L55-L142 (via LTS Wiki)
theorem descent_step {x y m n : ℤ} (hy : y ≠ 0)
    (h1 : x ^ 2 = m ^ 2 + n ^ 2) (h2 : y ^ 2 = 2 * m * n) (hg : Int.gcd m n = 1)
    (hm : m % 2 = 0) (hn : n % 2 = 1) :
    ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧ R ^ 2 < x ^ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hye : Even y := (Int.even_pow' two_ne_zero).mp ⟨2 * m' * n, by rw [h2]; ring⟩
  obtain ⟨y', rfl⟩ := hye
  have hy' : y' ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  -- `m' * n` is a square and `m'`, `n` are coprime, so both are squares up to sign
  have h3 : m' * n = y' ^ 2 := by
    have : 4 * (m' * n) = 4 * y' ^ 2 := by linear_combination (-1 : ℤ) * h2
    linarith
  have hc : IsCoprime m' n := (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_right
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h3
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
    (by rw [mul_comm]; exact h3)
  have hm2 : m' ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
  have hn2 : n ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h <;> exact hm'0 (by rw [h]; ring)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with h | h <;> exact hn0 (by rw [h]; ring)
  have hv2odd : v ^ 2 % 2 = 1 := by rcases hv with h | h <;> omega
  -- `x ^ 2 = (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2` is a second primitive Pythagorean triple
  have hpt : PythagoreanTriple (2 * u ^ 2) (v ^ 2) x := by
    show 2 * u ^ 2 * (2 * u ^ 2) + v ^ 2 * v ^ 2 = x * x
    linear_combination (-1 : ℤ) * h1 - 4 * hm2 - hn2
  have hgcd2 : Int.gcd (2 * u ^ 2) (v ^ 2) = 1 := by
    have e1 : (2 * u ^ 2) ^ 2 = (2 * m') ^ 2 := by linear_combination (-4 : ℤ) * hm2
    have e2 : (v ^ 2) ^ 2 = n ^ 2 := by linear_combination (-1 : ℤ) * hn2
    have hc2 : IsCoprime ((2 * u ^ 2) ^ 2) ((v ^ 2) ^ 2) := by
      rw [e1, e2]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hc2)
  obtain ⟨M, N, hcase, hxMN, hMN, -⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd2⟩
  rcases hcase with ⟨-, h⟩ | ⟨h21, h22⟩
  · exfalso
    have : v ^ 2 = 2 * (M * N) := by rw [h]; ring
    omega
  -- `M * N = u ^ 2` with `M`, `N` coprime, so both are squares up to sign
  have h4 : M * N = u ^ 2 := by linarith
  obtain ⟨R, hR⟩ := Int.sq_of_gcd_eq_one hMN h4
  obtain ⟨S, hS⟩ := Int.sq_of_gcd_eq_one (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact h4)
  have hM2 : M ^ 2 = R ^ 4 := by rcases hR with h | h <;> rw [h] <;> ring
  have hN2 : N ^ 2 = S ^ 4 := by rcases hS with h | h <;> rw [h] <;> ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hR0 : R ≠ 0 := by
    rintro rfl
    rcases hR with h | h <;> exact hM0 (by rw [h]; ring)
  have hS0 : S ≠ 0 := by
    rintro rfl
    rcases hS with h | h <;> exact hN0 (by rw [h]; ring)
  refine ⟨R, S, v, hR0, hS0, hv0, by linear_combination (-1 : ℤ) * hM2 + hN2 - h22, ?_⟩
  -- size: `R ^ 2 ≤ R ^ 4 = M ^ 2 < M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 = x ^ 2`
  have hx2 : x ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
    rcases hxMN with h | h
    · rw [h]
    · rw [h]
      ring
  have hR1 : 1 ≤ R ^ 2 := by
    have : 0 < R ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N ^ 2 := by
    have : 0 < N ^ 2 := by positivity
    omega
  have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have ht : R ^ 2 + 1 ≤ M ^ 2 + N ^ 2 := by linarith
  have ht2 : M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 := by nlinarith
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L145-L227 (via LTS Wiki)
theorem fermat_right_triangle_aux : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hxN hx hy hz heq
    by_cases hg : Int.gcd x y = 1
    · -- Coprime case: `(z, y ^ 2, x ^ 2)` is a primitive Pythagorean triple.
      have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
        show z * z + y ^ 2 * y ^ 2 = x ^ 2 * x ^ 2
        linear_combination (-1 : ℤ) * heq
      have hgz : Int.gcd z (y ^ 2) = 1 := by
        have hc : IsCoprime (x ^ 4) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
        have hc' : IsCoprime (x ^ 4 + y ^ 2 * (-(y ^ 2))) (y ^ 2) := hc.add_mul_left_left _
        have e : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination heq
        rw [e] at hc'
        exact Int.isCoprime_iff_gcd_eq_one.mp ((IsCoprime.pow_left_iff (by norm_num)).mp hc')
      obtain ⟨m, n, hcase, hx2, hmn, hpar⟩ :=
        PythagoreanTriple.coprime_classification.mp ⟨hpt, hgz⟩
      have hxpos : 0 < x ^ 2 := by positivity
      have hx2' : x ^ 2 = m ^ 2 + n ^ 2 := by
        rcases hx2 with h | h
        · exact h
        · exfalso
          linarith [sq_nonneg m, sq_nonneg n]
      rcases hcase with ⟨-, hy2⟩ | ⟨hz', hy2⟩
      · -- `y ^ 2 = 2 * m * n`: the descent step gives a smaller solution.
        have key : ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧
            R ^ 2 < x ^ 2 := by
          rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · exact descent_step hy hx2' hy2 hmn hm hn
          · exact descent_step hy (by rw [hx2']; ring) (by rw [hy2]; ring)
              (by rwa [Int.gcd_comm]) hn hm
        obtain ⟨R, S, v, hR, hS, hv, hRS, hlt⟩ := key
        exact ih R.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) R S v rfl
          hR hS hv hRS
      · -- `z = 2 * m * n` and `y ^ 2 = m ^ 2 - n ^ 2`: then `m ^ 4 - n ^ 4 = (x * y) ^ 2`.
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn1 : 0 < n ^ 2 := by positivity
        refine ih m.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr (by linarith))
          m n (x * y) rfl hm0 hn0 (mul_ne_zero hx hy) ?_
        linear_combination (-(y ^ 2)) * hx2' - (m ^ 2 + n ^ 2) * hy2
    · -- Common factor `g`: divide it out.
      have hg0 : Int.gcd x y ≠ 0 := fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : g ∣ x := hgdef ▸ Int.gcd_dvd_left ..
      obtain ⟨y', hy'⟩ : g ∣ y := hgdef ▸ Int.gcd_dvd_right ..
      have hgne : g ≠ 0 := by
        rw [hgdef]
        exact_mod_cast hg0
      have hdvd : g ^ 2 ∣ z := by
        have h : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← heq, hx', hy']; ring⟩
        exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
      obtain ⟨z', hz'⟩ := hdvd
      have hx'0 : x' ≠ 0 := by
        rintro rfl
        exact hx (by rw [hx']; ring)
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        exact hy (by rw [hy']; ring)
      have hz'0 : z' ≠ 0 := by
        rintro rfl
        exact hz (by rw [hz']; ring)
      have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        have h : g ^ 4 * (x' ^ 4 - y' ^ 4) = g ^ 4 * z' ^ 2 := by
          have h0 := heq
          rw [hx', hy', hz'] at h0
          linear_combination h0
        exact mul_left_cancel₀ (pow_ne_zero 4 hgne) h
      have hlt : x'.natAbs < N := by
        have h1 : x.natAbs = Int.gcd x y * x'.natAbs := by
          conv_lhs => rw [hx']
          rw [Int.natAbs_mul, hgdef, Int.natAbs_natCast]
        have h2 : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h3 : 2 ≤ Int.gcd x y := by omega
        rw [← hxN, h1]
        nlinarith
      exact ih x'.natAbs hlt x' y' z' rfl hx'0 hy'0 hz'0 heq'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c4e8f756cdd05271df911be0159104beca09625b/reductions/CongruentNumber.Tunnell_odd.R2.H1.R1.lean#L231-L233 (via LTS Wiki)
theorem fermat_right_triangle (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  fermat_right_triangle_aux x.natAbs x y z rfl hx hy hz

end CongruentNumberOneProof

-- If the equation held, the difference of two fourth powers would be a
-- nonzero square. This also proves the same result for composite bases.
theorem OMA.solution : OMA.R_oeis_a230494_R1_H1_R1.H1 := by
  intro x y hx _ h
  have hx1 : 1 < x ^ 4 := Nat.one_lt_pow (by decide) (by omega)
  have hy : 1 < y ^ 2 := by omega
  have hy' : (1 : ℤ) < (y : ℤ) ^ 2 := by exact_mod_cast hy
  have h' : (x : ℤ) ^ 4 + 1 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast h
  have hy0 : (y : ℤ) ≠ 0 := by
    intro he
    rw [he] at hy'
    norm_num at hy'
  apply CongruentNumberOneProof.fermat_right_triangle (y : ℤ) x ((y : ℤ) ^ 2 - 1)
    hy0 (by omega) (by omega)
  linear_combination -h'
