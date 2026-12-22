module

public import Grid.Comparison.SixSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# Summing the six individual height inequalities

The refund attached to a prime is charged only on rows where the prime
is measured. A prime above 3 can be measured in at most one of each
eligible pair of rows. This gives the maximum of two weight sums in
Proposition 4 rather than the sum of all six weights.
-/

@[expose] public noncomputable section
namespace ErdosWoods.Comparison.Four.Spectral
open Finset Real

def support (y : ℕ) := (block y).primeFactors

def measured (p : ℕ) (s : Site) : ℕ := if 5 ≤ p ∧ 0 < s.1 then 1 else 0

def refundAt (y p : ℕ) (j : Row) := measured p ((Row.ratio y j).exponents p)

def Calibration.term (C : Calibration) (y p : ℕ) (j : Row) :=
  C.loss p j ((Row.ratio y j).exponents p)

/-- Single-row estimates before any linear combination is chosen. All
quantities are in the same units. R p already includes the factor log p. -/
def Calibration.Six (C : Calibration) (y : ℕ) : Prop :=
  ∃ R : ℕ → ℝ, (∀ p, 0 ≤ R p) ∧ (∑ p ∈ support y, R p) ≤ C.refund ∧
    ∀ j : Row, C.height * log (Row.ratio y j).b ≤ (C.cost:ℝ) +
      ∑ p ∈ support y, (C.term y p j * log p + refundAt y p j * R p)

variable {p y : ℕ} {C : Calibration}

theorem removed_sum (hy : 0 < y) (j : Row) :
    (∑ p ∈ support y, ((if j.outside then C.height * removed p (vals y p) else 0 : ℕ) : ℝ) *
      log p) = C.height * log (j.rescale y) := by
  have mem : 3 ∈ support y := by
    obtain ⟨i,e,h⟩ := at_three hy
    exact small_mem hy Nat.prime_three h
  rw [sum_eq_single_of_mem 3 mem,Row.rescale_eq]
  · have eq : 0 < vals y 3 0 ↔ 3 ∣ y := by
      simp only [vals,Nat.add_zero]
      constructor
      · intro l
        by_contra h
        rw [Nat.factorization_eq_zero_of_not_dvd h] at l
        omega
      exact Nat.prime_three.factorization_pos_of_dvd hy.ne'
    simp only [removed,eq,true_and]
    split_ifs <;> norm_num <;> simp_all
  intro p _ ne
  simp [removed,ne]

/-- Move the loss from reducing the denominator onto the prime 3. -/
theorem charged {R : ℕ → ℝ} (hy : 0 < y) (j : Row)
    (row : C.height * log (Row.ratio y j).b ≤ (C.cost:ℝ) +
      ∑ p ∈ support y, (C.term y p j * log p + refundAt y p j * R p)) :
    C.height * (j.degree * log y) ≤ (C.cost:ℝ) +
      ∑ p ∈ support y, (C.adjusted p (vals y p) j * log p + refundAt y p j * R p) := by
  have h := mul_le_mul_of_nonneg_left (j.log_denominator hy) (Nat.cast_nonneg (α:=ℝ) C.height)
  have eq : ∀ p ∈ support y, C.adjusted p (vals y p) j =
      C.term y p j + (if j.outside then C.height * removed p (vals y p) else 0) := by
    intro p hp
    rw [Calibration.adjusted, Calibration.term, j.exponents hy (Nat.prime_of_mem_primeFactors hp)]
  have step : ∀ p ∈ support y, C.adjusted p (vals y p) j * log p + refundAt y p j * R p =
      (C.term y p j * log p + refundAt y p j * R p) +
        ((if j.outside then C.height * removed p (vals y p) else 0 : ℕ):ℝ) * log p := by
    intro p hp
    rw [eq p hp,Nat.cast_add]
    ring
  rw [Finset.sum_congr rfl step, sum_add_distrib, removed_sum hy]
  linarith only [h,row]

namespace Weights

def mix (w : Weights) (f : Row → ℝ) : ℝ :=
  w.a * (f .left + f .right) + w.b * (f .first + f .second) +
    w.c * (f .firstNeg + f .secondNeg)

theorem mix_mono (w : Weights) {f g : Row → ℝ} (h : ∀ j, f j ≤ g j) : w.mix f ≤ w.mix g := by
  unfold mix
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (h .left) (h .right)) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (h .first) (h .second)) (Nat.cast_nonneg _)))
    (mul_le_mul_of_nonneg_left (add_le_add (h .firstNeg) (h .secondNeg)) (Nat.cast_nonneg _))

theorem refund_bound (w : Weights) (hy : 0 < y) (hp : p ∈ support y) :
    w.apply (refundAt y p) ≤ w.peak := by
  by_cases hl : 5 ≤ p
  · obtain ⟨i,hi,pos,_,h⟩ := large_exponents hy hp hl
    have ne : p ≠ 3 := by omega
    interval_cases i <;>
      simp [refundAt,apply,h,measured,hl,places,removed,ne,single,pos,peak]
  simp [apply,refundAt,measured,hl]

theorem mix_degree (w : Weights) (x z : ℝ) :
    w.mix (fun j => x * (j.degree * z)) = x * w.degree * z := by
  simp [mix,degree,Row.degree,Row.outside]
  ring

theorem mix_terms (w : Weights) (s : Finset ℕ) (z : ℝ) (f g : ℕ → Row → ℕ) (R : ℕ → ℝ) :
    w.mix (fun j => z + ∑ p ∈ s, ((f p j:ℝ) * log p + g p j * R p)) =
      z * w.total + ∑ p ∈ s, (w.apply (f p) * log p + w.apply (g p) * R p) := by
  have h (p : ℕ) :
      w.apply (f p) * log p + w.apply (g p) * R p =
        w.mix (fun j => f p j * log p + g p j * R p) := by
    simp only [mix, apply, Nat.cast_add, Nat.cast_mul]
    ring
  simp_rw [h]
  simp only [mix, total, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    sum_add_distrib, ← mul_sum]
  ring

theorem weighted (w : Weights) (hy : 0 < y) (h : C.Six y) :
    C.height * w.degree * log y ≤ (C.cost : ℝ) * w.total + C.refund * w.peak +
      ∑ p ∈ support y, w.apply (C.adjusted p (vals y p)) * log p := by
  obtain ⟨R,nn,cap,rows⟩ := h
  have base := w.mix_mono (fun j => charged hy j (rows j))
  rw [mix_degree, mix_terms w (support y) _ (fun p => C.adjusted p (vals y p)) (refundAt y) R,
    sum_add_distrib] at base
  have bound : (∑ p ∈ support y, w.apply (refundAt y p) * R p) ≤ (C.refund:ℝ) * w.peak := by
    rw [mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (w.refund_bound hy hp)) (nn p)
  linarith only [base,bound]

#print axioms weighted
end Weights
end ErdosWoods.Comparison.Four.Spectral
