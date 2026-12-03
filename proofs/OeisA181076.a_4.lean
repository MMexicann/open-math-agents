import FormalConjectures.OEIS.«181076»

open PowerSeries OeisA181076

theorem OMA.solution : type_of% @OeisA181076.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3, 4}) ?_]
  · simp [pow_succ, coeff_mul, hannaLog]
    rfl'
  rintro (_ | _ | _ | _ | _ | d) <;> simp
  rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl) (d + 5)) 4 (by omega)]
  simp
