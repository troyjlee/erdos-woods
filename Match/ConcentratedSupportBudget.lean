import Match.ConcentratedSupportBound
import Match.HighLong

/-!
# Joint cost of the gap and the high part of the centre

Write X=x+1, Y=y+1. Let P be any divisor of X with XP⁹ ∣ Y.
The index-fifty bound can use E=Y/(XP⁹) as the entire excess.
On the other hand P² divides s−2, where 2(Y−X)=s X (X²−1).
Keeping both savings controls sP² even if P is composite.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.ConcentratedSupport
open Real

variable {x y s P : ℕ}

theorem paid_gap (lt : x<y) (lo : 2<s)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (fac : P∣x+1) (paid : (x+1)*P^9∣y+1) :
    P^2 ∣ s-2 := by
  obtain ⟨E,e⟩ := paid
  have h : 2*(P^9*E)+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<x+1)
    have t : s-2+2=s := by omega
    linarith only [e,gap,Nat.sub_add_cancel lt.le,congrArg (fun a => a*(x+1)) t]
  have d : P^2∣2*(P^9*E) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2≤9)) _) _
  exact (Nat.dvd_add_iff_right d).mpr (h ▸ dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd fac _) _)

theorem paid_budget (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (fac : P∣x+1) (paid : (x+1)*P^9∣y+1) :
    0.89834*log s + 0.91494*log P ≤ 0.536313*log ((x:ℝ)+1) + 21.911 := by
  obtain ⟨E,e⟩ := paid
  have pp := Nat.pos_of_dvd_of_pos fac (by omega)
  have ep : 0<E := Nat.pos_of_mul_pos_left (by omega : 0<(x+1)*P^9*E)
  have cap : y+1 ∣ E*(x+1)^10 := by
    rw [e,mul_comm ((x+1)*P^9),show (x+1)^10=(x+1)*(x+1)^9 by ring]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd fac _))
  have h := high_long_height_tight lt same div cap ep
  have g := (FinePair.excess_multiplier lt same div gap).2
  have w : log ((y:ℝ)+1) = log ((x:ℝ)+1) + 9*log P + log E := by
    rw [show (y:ℝ)+1=((x:ℝ)+1)*P^9*E by exact_mod_cast e,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
  linarith only [g,h,w,log_two_lt_d9]

theorem paid_product (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (fac : P∣x+1) (paid : (x+1)*P^9∣y+1) :
    log s + 2*log P < 0.79114*log ((x:ℝ)+1) + 46.64*log 2 := by
  have lo := (gap_floor lt same div gap).2
  have pg := paid_gap lt (by omega) gap fac paid
  have ps := Nat.le_of_dvd (by omega : 0<s-2) pg
  have pp := Nat.pos_of_dvd_of_pos fac (by omega)
  have lc := log_le_log (by positivity : (0:ℝ)<(P:ℝ)^2)
    (show (P:ℝ)^2≤s by exact_mod_cast (show P^2≤s by omega))
  rw [log_pow] at lc
  norm_num only [Nat.cast_ofNat] at lc
  have ub := paid_budget lt same div gap fac paid
  linarith only [ub,lc,log_centre_nonneg x,log_two_gt_d9]

theorem paid_lower {d : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (fac : P∣x+1) (paid : (x+1)*P^9∣y+1)
    (side : x+1<2*s*(P*d)^2) :
    x+1<2^229*d^10 := by
  have sp := (FinePair.excess_multiplier lt same div gap).1
  have pp := Nat.pos_of_dvd_of_pos fac (by omega)
  have dp : 0<d := Nat.pos_of_ne_zero (by intro h; simp [h] at side)
  have lc := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
    (show (x:ℝ)+1<2*s*((P:ℝ)*d)^2 by exact_mod_cast side)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) (by positivity)] at lc
  have h := paid_product lt same div gap fac paid
  have goal : (x:ℝ)+1<2^229*(d:ℝ)^10 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at lc ⊢
    linarith only [h,lc,log_nonneg (by exact_mod_cast dp : (1:ℝ)≤d),log_two_gt_d9]
  exact_mod_cast goal

#print axioms paid_product
#print axioms paid_lower
end ErdosWoods.Three.ConcentratedSupport
