import Match.Pair

/-!
# Summing the first two square-ratio estimates

The prime support for a four-term window includes one extra integer. In
these two rows its prime factors cost nothing unless they are already in
the first three terms. A common correction can be spent on at most one
row at any given prime.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Finset Real

/-- Keep up to k excess powers at each prime above three. -/
def repeated (k n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (Rates.repeats k p (n.factorization p) : ℝ) * log p

/-- The corresponding truncation at all primes, including 2 and 3. -/
def allRepeated (k n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, (min (n.factorization p-1) k : ℕ) * log p

def Rates.marked (w : Rates) (k n : ℕ) : ℝ :=
  if w.withSmall then allRepeated k n else repeated k n

theorem repeated_nonneg (k n : ℕ) : 0 ≤ repeated k n := by
  refine sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (log_nonneg ?_)
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le

variable {y p n : ℕ}

private theorem sum_support {f : ℕ → ℕ → ℕ} (hf : ∀ p, f p 0 = 0) (hy : 0 < y)
    (hd : n ∣ block y) :
    ∑ p ∈ support y, (f p (n.factorization p) : ℝ) * log p =
    ∑ p ∈ n.primeFactors, (f p (n.factorization p) : ℝ) * log p := by
  symm
  have h0 : block y ≠ 0 := by unfold block; positivity
  apply sum_subset (Nat.primeFactors_mono hd h0)
  intro p hp hn
  have z : n.factorization p = 0 := by
    by_contra h
    exact hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_factorization_pos h, (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)).ne'⟩)
  simp [z, hf]

private theorem sum_rad (hy : 0 < y) (hd : n ∣ block y) :
    (∑ p ∈ support y, (Rates.appears (n.factorization p) : ℝ) * log p) = log (rad n) := by
  rw [sum_support (f := fun _ => Rates.appears) (fun _ => rfl) hy hd]
  change _ = log (↑(∏ p ∈ n.primeFactors, p) : ℝ)
  rw [Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨pr, dv, hn⟩ := Nat.mem_primeFactors.mp hp
  simp [Rates.appears, (pr.factorization_pos_of_dvd hn dv).ne']

theorem sum_repeated (hy : 0 < y) (hd : n ∣ block y) (k : ℕ) :
    (∑ p ∈ support y, (Rates.repeats k p (n.factorization p) : ℝ) * log p) = repeated k n :=
  sum_support (f := Rates.repeats k) (by intro p; simp [Rates.repeats]) hy hd

private theorem sum_marked (hy : 0 < y) (hd : n ∣ block y) (k : ℕ) (w : Rates) :
    (∑ p ∈ support y, (w.depth k p (n.factorization p) : ℝ) * log p) = w.marked k n := by
  rw [sum_support (f := w.depth k) (by intro p; simp [Rates.depth,Rates.repeats]) hy hd]
  cases h : w.withSmall <;> simp [Rates.depth,Rates.marked,h,allRepeated,repeated]

private def endVal (y p : ℕ) := (y*(y+2)).factorization p
private def centre (y p : ℕ) := (y+1).factorization p

private theorem exclusive (hp : p.Prime) (y : ℕ) : endVal y p = 0 ∨ centre y p = 0 := by
  by_cases h : endVal y p = 0
  · exact .inl h
  have d : p ∣ y*(y+2) := Nat.dvd_of_factorization_pos h
  right
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have eq : (y+1)^2 = y*(y+2)+1 := by ring
  have d' := dvd_pow hd (by decide : 2 ≠ 0)
  rw [eq] at d'
  exact hp.not_dvd_one ((Nat.dvd_add_right d).mp d')

private theorem outer_dvd (y : ℕ) : y*(y+2) ∣ block y :=
  ⟨(y+1)*(y+3), by unfold block; ring⟩

private theorem centre_dvd (y : ℕ) : y+1 ∣ block y :=
  term_dvd_block y (show 1 < 4 by decide)

theorem log_split (hy : 0 < y) :
    log (tripleRad y) = log (rad (y*(y+2))) + log (rad (y+1)) := by
  unfold tripleRad
  rw [show y * (y+1) * (y+2) = (y*(y+2))*(y+1) by ring]
  have hd : (y*(y+2))*(y+1) ∣ block y := ⟨y+3, by unfold block; ring⟩
  rw [← sum_rad hy hd, ← sum_rad hy (outer_dvd y), ← sum_rad hy (centre_dvd y),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  have e := exclusive (Nat.prime_of_mem_primeFactors hp) y
  unfold endVal centre at e
  rcases e with h | h <;> simp [h,Rates.appears]

private theorem ratio_first (y p : ℕ) :
    (Row.ratio y .first).exponents p = (endVal y p, 2 * centre y p) := by
  simp [Row.ratio, Ratio.exponents, endVal, centre, Nat.factorization_pow]

private theorem ratio_neg (y p : ℕ) :
    (Row.ratio y .firstNeg).exponents p = (2 * centre y p, endVal y p) := by
  simp [Row.ratio, Ratio.exponents, endVal, centre, Nat.factorization_pow]

namespace Rates
variable {C : Calibration} {w : Rates}

private theorem rebate (w : Rates) (hp : p.Prime) (y : ℕ) :
    w.left * refundAt y p .first + w.right * refundAt y p .firstNeg ≤ max w.left w.right := by
  simp only [refundAt, ratio_first, ratio_neg, measured]
  rcases exclusive hp y with h | h
  · simp only [h, lt_self_iff_false, and_false, ite_false, Nat.mul_zero, Nat.zero_add]
    split <;> simp
  · simp only [h, Nat.mul_zero, lt_self_iff_false, and_false, ite_false, Nat.add_zero]
    split <;> simp

/-- Pay at most the larger weight for the shared correction. -/
private theorem rows (w : Rates) (h : C.Six y) :
    C.height * (w.left * log (Row.ratio y .first).b +
      w.right * log (Row.ratio y .firstNeg).b) ≤
    (w.left + (w.right:ℝ))*C.cost + (max w.left w.right:ℕ)* (C.refund:ℝ) +
    ∑ p ∈ support y, (w.charge C p (endVal y p) (centre y p) : ℝ) * log p := by
  obtain ⟨R,nn,cap,row⟩ := h
  have left := mul_le_mul_of_nonneg_left (row .first) (Nat.cast_nonneg (α:=ℝ) w.left)
  have right := mul_le_mul_of_nonneg_left (row .firstNeg) (Nat.cast_nonneg (α:=ℝ) w.right)
  rw [mul_add, mul_sum] at left right
  have cost (p : ℕ) (hp : p ∈ support y) :
      w.left * (C.term y p .first * log p + refundAt y p .first * R p) +
      w.right * (C.term y p .firstNeg * log p + refundAt y p .firstNeg * R p) ≤
      (w.charge C p (endVal y p) (centre y p) : ℝ) * log p +
        (max w.left w.right:ℕ) * R p := by
    have refund := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
      (w.rebate (Nat.prime_of_mem_primeFactors hp) y)) (nn p)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at refund
    simp only [Calibration.term, ratio_first, ratio_neg, charge, Nat.cast_add, Nat.cast_mul]
    linarith only [refund]
  have total := sum_le_sum cost
  rw [sum_add_distrib,sum_add_distrib] at total
  have rr := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) (max w.left w.right))
  rw [mul_sum] at rr
  linarith only [left,right,total,rr]

/-- Estimate the contribution of repeated primes before rounding the
coefficients of either radical. -/
private theorem costs (hy : 0 < y) (h : w.Valid C) :
    (∑ p ∈ support y, (w.charge C p (endVal y p) (centre y p) : ℝ) * log p) +
    w.outerSave * w.marked w.outerDepth (y*(y+2)) + w.middleSave * w.marked w.middleDepth (y+1) ≤
    w.outer * log (rad (y*(y+2))) + w.middle * log (rad (y+1)) +
      w.atTwo * log 2 + w.atThree * log 3 := by
  obtain ⟨_, _, h₂⟩ := at_two hy
  obtain ⟨_, _, h₃⟩ := at_three hy
  have small₂ : 2 ∈ support y := small_mem hy Nat.prime_two h₂
  have small₃ : 3 ∈ support y := small_mem hy Nat.prime_three h₃
  have cost (p : ℕ) (hp : p ∈ support y) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have test := h.bound pr (exclusive pr y)
    unfold Check at test
    exact mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr test)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
  have total := sum_le_sum cost
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, ite_mul, zero_mul, sum_ite_eq', small₂, small₃, ite_true,
    Nat.cast_ofNat, endVal, centre] at total
  rw [sum_marked hy (outer_dvd y), sum_marked hy (centre_dvd y),
    sum_rad hy (outer_dvd y), sum_rad hy (centre_dvd y)] at total
  exact total

/-- The two row costs, one common correction, two exceptional prime costs
and a denominator adjustment in the negative row. -/
def fee (w : Rates) (C : Calibration) : ℕ :=
  10^10 * ((w.left + w.right) * C.cost + max w.left w.right * C.refund) +
    w.atTwo * 6931471808 + w.atThree * 10986122888 + C.height * w.right

theorem estimate (ready : Row.Ready y C.cut) (valid : w.Valid C) (h : C.Six y) :
    (2:ℝ) * C.height * (w.left + (w.right:ℝ)) * log (y+1:ℕ) +
      ((w.outer:ℝ) - w.middle) * log (rad (y+1)) +
      w.outerSave * w.marked w.outerDepth (y*(y+2)) + w.middleSave * w.marked w.middleDepth (y+1) ≤
    w.outer * log (tripleRad y) + (w.fee C : ℝ) / 10^10 := by
  have h36 : Row.Ready y 36 :=
    ⟨ready.1, le_trans (by decide : 3*2^36 ≤ 3*2^41) ready.1⟩
  have gap := Ratio.log_difference (Row.primitive ready.positive .first) (Row.small h36 .first)
  have expr : log (Row.ratio y .first).b = 2 * log (y+1:ℕ) := by
    change log (↑((y+1)^2:ℕ) : ℝ) = _
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  change log (Row.ratio y .first).b - log (Row.ratio y .firstNeg).b ≤ _ at gap
  have rel := mul_le_mul_of_nonneg_left gap
    (by positivity : (0:ℝ) ≤ (C.height:ℝ) * w.right)
  have first := w.rows h
  rw [expr] at first rel
  have over :
      (w.left + (w.right:ℝ))*C.cost + (max w.left w.right:ℕ)* (C.refund:ℝ) +
      w.atTwo * log 2 + w.atThree * log 3 + (C.height:ℝ) * w.right / 10^10 ≤
      (w.fee C : ℝ)/10^10 := by
    unfold fee
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith only [
      mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) w.atTwo),
      mul_le_mul_of_nonneg_left log_three_lt_d9.le (Nat.cast_nonneg (α:=ℝ) w.atThree)]
  rw [log_split ready.positive]
  have costs' := costs ready.positive valid
  linarith! only [first,rel,costs',over]

end Rates
end ErdosWoods.Three
