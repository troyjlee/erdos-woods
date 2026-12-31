import Match.FineGap

/-! # Extending the clipped row comparison through fourteen powers

This is the local comparison from Match.Pair and Match.Costs with
the upper endpoint of the finite certificate raised from 12 to 14.
Ordinary exponents are still monotone past the last tested entry.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three
open Comparison.Four Comparison.Four.Spectral Finset Real
namespace Rates
variable (w : Rates) (C : Calibration)

def Extended : Prop :=
  C.Decreasing ∧ w.outerDepth ≤ 13 ∧ w.middleDepth ≤ 13 ∧
    ∀ p ∈ [2,3,5], ∀ e ∈ List.range 15, w.Check C p e 0 ∧ w.Check C p 0 e

instance : Decidable (w.Extended C) := by
  unfold Extended Check
  infer_instance

private theorem loss_mono {p a b x z : ℕ} (h : C.Decreasing) (j : Row)
    (ha : min a 4 = min x 4) (hb : min b 4 = min z 4)
    (hx : x ≤ a) (hz : z ≤ b) :
    C.loss p j (a,b) ≤ C.loss p j (x,z) := by
  have za : a = 0 ↔ x = 0 := by omega
  have zb : b = 0 ↔ z = 0 := by omega
  simp only [Calibration.loss]
  split
  · apply Nat.add_le_add
    · by_cases h₀ : x = 0
      · rw [za.mpr h₀, h₀]
      exact h.subseq (by omega) hx
    · by_cases h₀ : z = 0
      · rw [zb.mpr h₀, h₀]
      exact C.V_subseq (by omega) hz
  have eq : C.exceptional p a = C.exceptional p x := by
    unfold Calibration.exceptional
    split_ifs <;> first | rfl | omega
  simp only [Calibration.special, za, zb, eq]
  split_ifs <;> first | exact le_rfl | exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hz _)

private theorem clipped {p a b : ℕ} (h : C.Decreasing) :
    w.charge C p a b ≤ w.charge C (min p 5) (min a 14) (min b 14) := by
  have eq (j : Row) (u : Site) : C.loss (min p 5) j u = C.loss p j u := by
    by_cases hp : 5 ≤ p
    · simp [Calibration.loss, hp]
    rw [min_eq_left (by omega : p ≤ 5)]
  unfold charge
  rw [eq, eq]
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;> apply loss_mono C h <;> omega

variable {w C}

theorem Extended.bound (h : w.Extended C) {p a b : ℕ} (hp : p.Prime) (hab : a = 0 ∨ b = 0) :
    w.Check C p a b := by
  have two := hp.two_le
  have four : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have hs : min p 5 ∈ [2,3,5] := by simp; omega
  have small : w.Check C (min p 5) (min a 14) (min b 14) := by
    rcases hab with rfl | rfl
    · exact (h.2.2.2 _ hs _ (List.mem_range.mpr (by omega : min b 14 < 15))).2
    · exact (h.2.2.2 _ hs _ (List.mem_range.mpr (by omega : min a 14 < 15))).1
  have ha := h.2.1
  have hb := h.2.2.1
  have same₁ : w.depth w.outerDepth (min p 5) (min a 14) = w.depth w.outerDepth p a := by
    unfold depth repeats; split_ifs <;> omega
  have same₂ : w.depth w.middleDepth (min p 5) (min b 14) = w.depth w.middleDepth p b := by
    unfold depth repeats; split_ifs <;> omega
  have same (c : ℕ) : appears (min c 14) = appears c := by
    unfold appears; split_ifs <;> omega
  unfold Check at *
  simp only [same₁, same₂, same,
    show (min p 5 = 2) = (p = 2) by apply propext; omega,
    show (min p 5 = 3) = (p = 3) by apply propext; omega] at small
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (clipped w C h.1) _) _) small

end Rates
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
private theorem costs (hy : 0 < y) (h : w.Extended C) :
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

theorem extended_estimate (ready : Row.Ready y C.cut) (valid : w.Extended C) (h : C.Six y) :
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
