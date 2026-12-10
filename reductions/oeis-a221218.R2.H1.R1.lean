import OMAReductions.R_oeis_a221218_R2

namespace OMA.R_oeis_a221218_R2_H1_R1

open OMA.S_oeis_a221218

private theorem pair_coprime (n : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    (st n t).1.Coprime (st n t).2 := by
  induction t with
  | zero =>
    change (Nat.nth Nat.Prime (n-1)).Coprime (Nat.nth Nat.Prime n)
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n-1)
    have hq := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    exact (Nat.coprime_primes hp hq).2
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (show n-1 < n by omega)).ne
  | succ t ih =>
    have h := Nat.coprime_add_self_right.mpr ih.symm
    change (st n t).2.Coprime (f ((st n t).1 + (st n t).2))
    unfold f
    split
    · exact h.coprime_dvd_right (Nat.minFac_dvd _)
    · exact h

private theorem ray_sum (v : ℕ × ℕ) (k : ℕ) :
    let w := (fun z : ℕ × ℕ => (z.2, z.1 + z.2))^[k] v
    w.1 + w.2 = Nat.fib (k+1) * v.1 + Nat.fib (k+2) * v.2 := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    dsimp only
    rw [ih]
    rw [show Nat.fib (k.succ+2) = Nat.fib (k+1) + Nat.fib (k+2) from Nat.fib_add_two]
    ring

/-- The first three starts belong to one 36-state cycle. The fourth enters that
    cycle after twelve transitions. Every state listed reaches a semiprime sum
    in at most ten ordinary Fibonacci steps. -/
private theorem small_starts (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 4) (t : ℕ) :
    ∃ j : ℕ, let w := (fun v : ℕ × ℕ => (v.2, v.1 + v.2))^[j] (st n t)
             (w.1 + w.2).primeFactorsList.length = 2 := by
  let states : List (ℕ × ℕ) :=
    [(2,3),(3,5),(5,8),(8,13),(13,3),(3,16),(16,19),(19,5),
     (5,24),(24,29),(29,53),(53,2),(2,5),(5,7),(7,12),(12,19),
     (19,31),(31,50),(50,81),(81,131),(131,212),(212,343),(343,555),(555,2),
     (2,557),(557,13),(13,570),(570,11),(11,7),(7,18),(18,5),(5,23),
     (23,28),(28,3),(3,31),(31,2),(7,11),(11,18),(18,29),(29,47),
     (47,76),(76,3),(3,79),(79,2),(2,81),(81,83),(83,164),(164,13)]
  have closed : states.all (fun v => states.contains (v.2, f (v.1+v.2))) = true := by
    decide +kernel
  have hits : states.all (fun v => (List.range 11).any (fun j =>
      let w := (fun z : ℕ × ℕ => (z.2, z.1 + z.2))^[j] v
      decide ((w.1 + w.2).primeFactorsList.length = 2))) = true := by
    decide +kernel
  have mem : st n t ∈ states := by
    induction t with
    | zero =>
      interval_cases n <;> norm_num [st, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven] <;> decide
    | succ t ih =>
      exact List.contains_iff_mem.mp (List.all_eq_true.mp closed (st n t) ih)
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp hits (st n t) mem)
  exact ⟨j, of_decide_eq_true hj⟩

/-- First reset on a ray starting at two consecutive primes beyond the four certified starts. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∃ k : ℕ,
  (Nat.fib (k+1) * Nat.nth Nat.Prime (n-1) +
   Nat.fib (k+2) * Nat.nth Nat.Prime n).primeFactorsList.length = 2

/-- The next reset after an actual semiprime sum. The two coefficients multiply a
    number and a prime coprime to it. Only states immediately following a reset occur. -/
def H2 : Prop := ∀ n t : ℕ, 5 ≤ n →
  let v := st n t
  let s := v.1 + v.2
  s.primeFactorsList.length = 2 → s.minFac.Prime → v.2.Coprime s.minFac →
  ∃ k : ℕ, (Nat.fib (k+1) * v.2 + Nat.fib (k+2) * s.minFac).primeFactorsList.length = 2

theorem main : H1 → H2 → OMA.R_oeis_a221218_R2.H1 := by
  intro initial reset n hn t
  by_cases small : n ≤ 4
  · exact small_starts n hn small t
  have hn5 : 5 ≤ n := by omega
  induction t with
  | zero =>
    obtain ⟨k, hk⟩ := initial n hn5
    exact ⟨k, by simpa only [ray_sum, st] using hk⟩
  | succ t ih =>
    let v := st n t
    by_cases hit : (v.1+v.2).primeFactorsList.length = 2
    · have hp : (v.1+v.2).minFac.Prime := Nat.minFac_prime (by
        intro he
        simp [he] at hit)
      have cop := Nat.coprime_add_self_right.mpr (pair_coprime n hn t).symm
      obtain ⟨k, hk⟩ := reset n t hn5 hit hp (cop.coprime_dvd_right (Nat.minFac_dvd _))
      refine ⟨k, ?_⟩
      change (let w := (fun z : ℕ × ℕ => (z.2,z.1+z.2))^[k] (v.2,f (v.1+v.2))
              (w.1 + w.2).primeFactorsList.length = 2)
      simpa only [ray_sum, f, if_pos hit] using hk
    · obtain ⟨j, hj⟩ := ih
      cases j with
      | zero => exact (hit hj).elim
      | succ j =>
        refine ⟨j, ?_⟩
        change (let w := (fun z : ℕ × ℕ => (z.2,z.1+z.2))^[j] (v.2,f (v.1+v.2))
                (w.1 + w.2).primeFactorsList.length = 2)
        simpa only [f, if_neg hit, Function.iterate_succ_apply] using hj

end OMA.R_oeis_a221218_R2_H1_R1
