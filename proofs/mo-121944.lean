import OMAStatements.S_mo_121944

open Polynomial Matrix OMA.S_mo_121944
open scoped BigOperators

-- Original proof by @cclyles. Previous shortening by @rodolfoquint.
theorem OMA.solution : type_of% @main := by
  -- P is the cyclic basis obtained from the last standard basis vector.
  let P : Matrix (Fin 8) (Fin 8) ℚ :=
    !![0,0,0,1,2,4,8,32; 0,0,0,-1,2,4,8,0; 0,0,0,-1,-2,4,8,32; 0,0,0,1,-2,4,8,0;
       0,0,1,-1,-2,-4,8,32; 0,0,-1,1,-2,-4,8,0; 0,1,-1,1,2,-4,8,32; 1,-1,1,-1,2,-4,8,0]
  let Q := (1/64 : ℚ) •
    (!![-64,-64,64,64,-64,-64,64,64; -64,0,0,64,0,-64,64,0; 0,0,-32,32,32,-32,0,0;
        16,-16,-16,16,0,0,0,0; 8,8,-8,-8,0,0,0,0; 0,0,4,4,-4,-4,0,0;
        0,4,-2,2,2,2,0,0; 1,-1,1,-1,0,0,0,0] : Matrix (Fin 8) (Fin 8) ℚ)
  let B : Matrix (Fin 8) (Fin 8) ℚ :=
    !![0,0,0,0,0,0,0,-256; 1,0,0,0,0,0,0,-128; 0,1,0,0,0,0,0,64; 0,0,1,0,0,0,0,32;
       0,0,0,1,0,0,0,16; 0,0,0,0,1,0,0,-8; 0,0,0,0,0,1,0,4; 0,0,0,0,0,0,1,2]
  have hPQ : P * Q = 1 := by decide +kernel
  have hQP : Q * P = 1 := by decide +kernel
  have hAP : givenMatrix * P = P * B := by decide +kernel
  have hsimilar : givenMatrix.charpoly = B.charpoly := by
    calc
      _ = ((P * B) * Q).charpoly := by rw [← hAP, mul_assoc, hPQ, mul_one]
      _ = (Q * (P * B)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = _ := by rw [← mul_assoc, hQP, one_mul]
  rw [hsimilar]
  let e : Fin 8 → ℚ := Pi.single 0 1
  have shift : ∀ i : Fin 7, B.col i.castSucc = Pi.single i.succ 1 := by decide +kernel
  have powers (i : ℕ) (hi : i < 8) : B ^ i *ᵥ e = Pi.single (⟨i, hi⟩ : Fin 8) 1 := by
    induction i with
    | zero => simp only [pow_zero, Matrix.one_mulVec] <;> rfl
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_single_one]
      exact shift ⟨i, by omega⟩
  have powersFin (i : Fin 8) : B ^ (i : ℕ) *ᵥ e = Pi.single i 1 := powers i i.isLt
  have last : B ^ 8 *ᵥ e = B.col 7 := by
    change B ^ (7 + 1) *ᵥ e = _
    rw [pow_succ', ← Matrix.mulVec_mulVec, powers 7 (by decide), Matrix.mulVec_single_one] <;> rfl
  have degree : B.charpoly.natDegree = 8 := by simp
  have leading : B.charpoly.coeff 8 = 1 := by
    have h := B.charpoly_monic
    change B.charpoly.coeff B.charpoly.natDegree = 1 at h
    simpa only [degree] using h
  -- Cayley–Hamilton on the first coordinate vector determines the companion coefficients.
  have h := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℚ => M *ᵥ e) (aeval_self_charpoly B)
  rw [aeval_eq_sum_range, degree, Matrix.sum_mulVec, Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range, Matrix.zero_mulVec] at h
  simp only [Matrix.smul_mulVec, powersFin, last, leading, one_smul] at h
  have coeff (i : Fin 8) : B.charpoly.coeff i = -B i 7 := by
    have hi := congrFun h i
    simp [Finset.sum_apply, Pi.single_apply, Matrix.col_apply] at hi
    exact eq_neg_of_add_eq_zero_left hi
  calc
    _ = (∑ i : Fin 8, Polynomial.C (B.charpoly.coeff i) * X ^ (i : ℕ)) + X ^ 8 := by
      conv_lhs => rw [B.charpoly.as_sum_range_C_mul_X_pow, degree, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range, leading, map_one, one_mul]
    _ = _ := by
      simp only [coeff]
      norm_num [B, Fin.sum_univ_succ, Polynomial.C_ofNat] <;> ring
