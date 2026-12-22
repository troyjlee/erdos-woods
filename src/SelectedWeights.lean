import SelectedPlaces
import Grid.Comparison.SixIntegralLocal
import Grid.Comparison.SixNonzero

/-!
# Principal twelfth roots at the measured places of each reduced ratio

When the reduced weight is positive, the denominator is a local
unit. The closest twelfth root then gives at least e − vₚ(12) digits.
The extra reduction in the weight at 2 and 3 gives respectively
one and one half digits of additional contact.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Selected

def rate (q : Ratio) (p : ℕ) : ℝ := effWeight p (q.z.factorization p)

variable {q : Ratio} {s : Size} {p e : ℕ}

theorem rate_nonneg (q : Ratio) (p : ℕ) : 0 ≤ rate q p := effWeight_nonneg _ _

theorem rate_measured (positive : 0 < rate q p) : 0 < q.z.factorization p := by
  have h : (0:ℝ) ≤ (deficit p (q.z.factorization p):ℝ) :=
    by exact_mod_cast deficit_nonneg p (q.z.factorization p)
  have lt := h.trans_lt (sub_pos.mp positive)
  exact_mod_cast lt

theorem denominator_unit (hq : q.Primitive) (hp : p.Prime)
    (measured : 0 < q.z.factorization p) : ¬p ∣ q.b := by
  intro hb
  have hz := Nat.dvd_of_factorization_pos measured.ne'
  obtain ⟨_,_,_,cop,eq⟩ := hq
  have ha : p ∣ q.a := by
    split at eq
    · exact (Nat.dvd_add_right hb).mp (eq ▸ hz)
    · exact (Nat.dvd_add_right hz).mp (eq ▸ hb)
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.coprime_dvd_left ha cop) hb

theorem signed_ratio (hq : q.Primitive) :
    (q.b:ℚ)*q.value = ((if q.neg then -(q.a:ℤ) else (q.a:ℤ)):ℤ) := by
  have b : (q.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.2.1.ne'
  rw [Ratio.value,mul_div_cancel₀ _ b]
  split <;> simp

theorem difference (hq : q.Primitive) : (q.b:ℚ)*(q.value-1) = -(q.z:ℚ) := by
  rw [mul_sub,signed_ratio hq,mul_one]
  obtain ⟨_,_,_,_,eq⟩ := hq
  split at eq
  · rename_i h
    rw [ite_eq_left h,eq]
    push_cast
    ring
  · rename_i h
    rw [ite_eq_right h,eq]
    push_cast
    ring

theorem value_ne (hq : q.Primitive) : q.value ≠ 0 := by
  unfold Ratio.value
  apply div_ne_zero _ (Nat.cast_ne_zero.mpr hq.2.1.ne')
  split
  · exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.1.ne')
  · exact Nat.cast_ne_zero.mpr hq.1.ne'

theorem value_lt (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) : |(q.value:ℝ)| < 1 := by
  have h := Ratio.norm_value hq (s:=s) small
  rw [Complex.norm_ratCast] at h
  exact h.trans_lt ((eps_small s).trans_lt (by norm_num))

theorem log_difference {E : Type*} [Field E] [NumberField E] (v : FinPlace E)
    (hq : q.Primitive) (measured : 0 < q.z.factorization v.resPrime.val) :
    -log (v.abv ((q.value:E)-1)) =
      (q.z.factorization v.resPrime.val:ℝ)*log v.resPrime.val := by
  have eq : (q.b:E)*((q.value:E)-1) = -(q.z:E) := by
    simpa using congrArg (fun x : ℚ => (x:E)) (difference hq)
  have h := congrArg v.abv eq
  rw [map_mul,nat_unit v (denominator_unit hq v.resPrime.property measured),
      one_mul,AbsoluteValue.map_neg] at h
  rw [h,nat_log v hq.2.2.1.ne']

theorem twelve_exp (hp : p.Prime) :
    (12:ℕ).factorization p = if p=2 then 2 else if p=3 then 1 else 0 := by
  have hx (l : ℕ) (hl : Nat.Prime l) : l.factorization p = if p=l then 1 else 0 := by
    split
    · subst p
      exact hl.factorization_self
    · exact Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq hp hl).mp (by assumption))
  rw [show 12 = (2:ℕ)^2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hx 2 Nat.prime_two,
    hx 3 Nat.prime_three]
  split_ifs <;> omega

theorem deficit_ge (hp : p.Prime) (positive : 0 < effWeight p e) :
    ((12:ℕ).factorization p:ℝ) ≤ (deficit p e:ℝ) := by
  rw [twelve_exp hp]
  unfold effWeight deficit at *
  split_ifs at * <;> push_cast at * <;>
    rcases le_total (e:ℝ) 3 with h|h <;> grind

end Selected

namespace Radicals
open Selected
variable {q : Ratio} {E : Type*} [Field E] [NumberField E] (r : Radicals q.value E)

theorem measured_nearest (v : FinPlace E) (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (he : 0 < q.z.factorization v.resPrime.val) :
    ((q.z.factorization v.resPrime.val:ℝ) - (12:ℕ).factorization v.resPrime.val) *
      log v.resPrime.val ≤ -log (v.abv (r.U-r.nearest v)) := by
  have h := r.nearest_log v ht
  rw [Selected.log_difference v hq he] at h
  have h₁ := nat_log v (n:=12) (by decide)
  rw [Nat.cast_ofNat] at h₁
  linarith only [h,h₁]

theorem measured_rate (v : FinPlace E) (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (positive : 0 < rate q v.resPrime.val) :
    rate q v.resPrime.val * log v.resPrime.val ≤ -log (v.abv (r.U-r.nearest v)) := by
  have hp := v.resPrime.property
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (deficit_ge hp positive) _)
    (log_nonneg (by exact_mod_cast hp.one_le))).trans
    (r.measured_nearest v hq ht (rate_measured positive))

end Radicals
#print axioms Radicals.measured_rate
end ErdosWoods.Comparison.Orders
