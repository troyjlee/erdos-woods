import Match.Relative

/-!
# Repeated prime factors forced by a large increase

Suppose two positive integers have the same prime support and the
larger one is divisible by neither three nor eight. Once their ratio
is at least 4·5^k the first k excess prime factors above three must
contribute at least k log 5, whether concentrated or spread out.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Real Finset

variable {m n p y : ℕ}

theorem log_sum (h : 0 < m) :
    log (m:ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h.ne', Nat.cast_prod]
  rw [log_prod (by
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  simp only [Nat.cast_pow, log_pow]

theorem log_rad_sum (m : ℕ) :
    log (rad m) = ∑ p ∈ m.primeFactors, log p := by
  change log (↑(∏ p ∈ m.primeFactors, p) : ℝ) = _
  rw [Nat.cast_prod, log_prod (fun _ hp => by exact_mod_cast
    (Nat.prime_of_mem_primeFactors hp).ne_zero)]

theorem growth (k : ℕ) (hn : 0 < n) (same : n.primeFactors = m.primeFactors)
    (e : ¬8 ∣ m) (t : ¬3 ∣ m) (big : 4 * 5^k * n ≤ m) :
    (k:ℝ) * log 5 ≤ repeated k m := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) big
  by_cases high : ∃ p ∈ m.primeFactors, 5 ≤ p ∧ k+1 ≤ m.factorization p
  · obtain ⟨p,hp,h5,hk⟩ := high
    have one : Rates.repeats k p (m.factorization p) = k := by
      simp only [Rates.repeats, ite_eq_left h5, min_eq_right (by omega : k ≤ m.factorization p-1)]
    refine (mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ) < 5)
      (by exact_mod_cast h5 : (5:ℝ) ≤ p)) (Nat.cast_nonneg k)).trans ?_
    have le : (Rates.repeats k p (m.factorization p) : ℝ) * log p ≤ repeated k m :=
      single_le_sum (f := fun q => (Rates.repeats k q (m.factorization q):ℝ)*log q)
        (fun _ hq => mul_nonneg (Nat.cast_nonneg _)
          (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le))) hp
    rwa [one] at le
  have low (p : ℕ) (hp : p ∈ m.primeFactors) :
      (m.factorization p:ℝ) * log p ≤ log p +
        Rates.repeats k p (m.factorization p) * log p + if p = 2 then 2 * log 2 else 0 := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have nn : 0 ≤ log p := log_nonneg (by exact_mod_cast pr.one_le)
    by_cases small : p = 2
    · subst p
      have h₈ : m.factorization 2 < 3 :=
        lt_of_not_ge fun h => e ((pr.pow_dvd_iff_le_factorization hm.ne').mpr h)
      have two : (m.factorization 2:ℝ) ≤ 2 := by exact_mod_cast (by omega : m.factorization 2 ≤ 2)
      norm_num [Rates.repeats] at nn ⊢
      linarith only [nn,mul_le_mul_of_nonneg_right two nn]
    have h5 : 5 ≤ p := by
      have n₃ : p ≠ 3 := by rintro rfl; contradiction
      have n₄ : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pr
      have := pr.two_le
      omega
    have less : m.factorization p < k+1 := lt_of_not_ge fun h => high ⟨p,hp,h5,h⟩
    have eq : 1 + Rates.repeats k p (m.factorization p) = m.factorization p := by
      have := pr.factorization_pos_of_dvd hm.ne' dv
      rw [Rates.repeats, ite_eq_left h5]
      omega
    have cast := congrArg (Nat.cast (R:=ℝ)) eq
    rw [Nat.cast_add, Nat.cast_one] at cast
    rw [ite_eq_right small, add_zero, ← cast, add_mul, one_mul]
  have total := sum_le_sum low
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', ← log_sum hm, ← log_rad_sum,
    show rad m = rad n by simp [rad, same]] at total
  have extra : (if 2 ∈ m.primeFactors then 2 * log 2 else 0) ≤ 2 * log 2 := by
    split <;> first | exact le_rfl | positivity
  have goal : log (4 * 5^k * (n:ℝ)) ≤ log m :=
    log_le_log (by positivity) (by exact_mod_cast big)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_four_eq] at goal
  unfold repeated
  linarith only [total,extra,goal,log_rad_le hn]

/-- The endpoints differ by two, so no prime counted by `repeated` is shared. -/
theorem end_repeats (k : ℕ) (hy : 0 < y) :
    repeated k (y*(y+2)) = repeated k y + repeated k (y+2) := by
  have d : y*(y+2) ∣ block y := ⟨(y+1)*(y+3), by unfold block; ring⟩
  have left : y ∣ block y := term_dvd_block y (show 0 < 4 by decide)
  have right : y+2 ∣ block y := term_dvd_block y (show 2 < 4 by decide)
  rw [← sum_repeated hy d, ← sum_repeated hy left, ← sum_repeated hy right,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  rw [Nat.factorization_mul hy.ne' (by omega), Finsupp.add_apply]
  by_cases h5 : 5 ≤ p
  · have z : y.factorization p = 0 ∨ (y+2).factorization p = 0 := by
      by_cases z : y.factorization p = 0
      · exact .inl z
      right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro dv
      have := Nat.le_of_dvd (by decide : 0 < 2)
        ((Nat.dvd_add_right (Nat.dvd_of_factorization_pos z)).mp dv)
      omega
    rcases z with z | z <;> simp [z,Rates.repeats]
  simp [Rates.repeats,h5]

theorem log_rad_eight (h : 0 < n) (div : 8 ∣ n) :
    log (rad n) + 2 * log 2 ≤ log (n:ℝ) := by
  obtain ⟨k,rfl⟩ := div
  have dv : rad (8*k) ∣ 2*k := by
    refine prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
    intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    rcases pr.dvd_mul.mp d with e|e
    · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow (show p ∣ 2^3 from e)) k
    · exact dvd_mul_of_dvd_right e 2
  have le : rad (8*k) * 4 ≤ 8*k :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by omega : 0 < 2*k) dv))
      (by omega)
  have pos := pos_rad (8*k)
  have step : log (rad (8*k) * (4:ℝ)) ≤ log ((8*k : ℕ):ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast le)
  rwa [log_mul (by positivity) (by positivity), log_four_eq] at step

end ErdosWoods.Three
