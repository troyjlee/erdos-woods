import RelativeShared

/-!
# First readings in a weighted flag basis

The scaling T has valuation half the imposed weight. Its inverse acts
on the transverse coordinate. The first equation at the lower frequency
therefore restricts the *unscaled* longitudinal input; this is precisely
the input whose higher-frequency value is governed by Frobenius.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open ErdosWoods.Comparison.Four.Spectral
variable {p : Nat.Primes}

def weighted {K : Type*} [Field K] (A B T a d : K) := A*T*a + B/T*d

theorem input_bound {K : Type} [Field K] [NumberField K] (P : Prism p K)
    (i : OAI.NumberTheory.Beal.Jets.Slot p K) (a : P.R) :
    VBound p.val (P.ev i a) 0 := by
  rw [VBound,neg_zero,Real.rpow_zero]
  exact P.norm_ev_le_one ..

variable {A B T a d : ℂ_[p]} {u v q : ℝ}

theorem first_bound (hA : VBound p.val A u) (hB : VBound p.val B v)
    (hT : VExact p.val T q) {t : ℝ} (ha : VBound p.val a t) (hd : VBound p.val d 0) :
    VBound p.val (weighted A B T a d) (min (u + q + t) (v-q)) := by
  have hi := ((hA.mul hT.bound).mul ha).add_min ((hB.div hT).mul hd)
  rw [add_zero] at hi
  exact hi

theorem isolated (hA : VBound p.val A u) (hB : VBound p.val B (u+v))
    (hT : VExact p.val T q) (ha : VBound p.val a 0) (hd : VBound p.val d 0) :
    VBound p.val (weighted A B T a d) (u + min q (v-q)) := by
  rw [add_min,← add_sub_assoc]
  simpa only [add_zero] using first_bound hA hB hT ha hd

theorem forces (hA : VExact p.val A 0) (hB : VBound p.val B v)
    (hT : VExact p.val T q) (hd : VBound p.val d 0) (low : weighted A B T a d = 0) :
    VBound p.val a (v-2*q) := by
  have hi := ((hB.div hT).mul hd).neg
  rw [add_zero,← eq_neg_of_add_eq_zero_left low] at hi
  apply (hA.mul hT).cancel_left
  convert hi using 1
  ring

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)
  (P : Prism p r.coeff) (ι : E →+* ℂ_[p]) (s : ℕ) {b c : Bool}
  {x : Slot} {w : Shift} {e : ℕ}

theorem positive_weight (h : w.Valid x) (hp : w.p = p.val)
    (hb : x.k = power b) (hc : w.low = power c) (he : 0 < e) (ht : x.order < w.q)
    (a d : P.R) (z : ℝ) {L M S : ℂ_[p]}
    (hL : VExact p.val L 0) (hM : VBound p.val M e)
    (hS : VExact p.val S (z / w.q / 2))
    (low : weighted L M S (P.ev (s,r.branch ι c) a) (P.ev (s,r.branch ι c) d) = 0)
    (hA : VBound p.val A 0) (hB : VBound p.val B (x.order*e+1 : ℝ))
    (hT : VExact p.val T (z/2)) :
    VBound p.val (weighted A B T (P.ev (s+w.step,r.branch ι b) a)
      (P.ev (s+w.step,r.branch ι b) d)) (1 + min (z/2) (x.order*e - z/2)) := by
  have hlo := forces hL hM hS (input_bound P _ d) low
  have hhi := share_bound r P ι s h hp hb hc a hlo
  have hq : (w.q:ℝ) ≠ 0 := by exact_mod_cast (pow_pos h.2.1.pos w.step).ne'
  rw [show (w.q:ℝ)*(e - 2*(z/w.q/2)) = w.q*e-z by field_simp] at hhi
  have hfirst := first_bound hA hB hT hhi (input_bound P (s+w.step,r.branch ι b) d)
  rw [zero_add] at hfirst
  exact hfirst.mono (Shift.measured_min z he ht)

#print axioms isolated
#print axioms positive_weight
end ErdosWoods.Comparison.Orders.Relative
