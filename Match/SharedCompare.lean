import Match.SharedSize

/-! # A shared part of the excess identifies a partner -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 6000
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders

namespace SharedExcess
variable {X H F T D s : ℕ}

def enough (X H F T : ℕ) : Prop :=
  2^100*F ≤ H^10 ∨ 2^5338*F^54 ≤ X ∨ 2^1320*F^15*T^4 ≤ X

theorem compare (hp : 3≤H) (fp : 0<F) (tp : 0<T)
    (dp : 0<D) (sp : 0<s)
    (u : log s + 1.0137*log H ≤ 0.59699*log X + 31.728*log 2)
    (l : 0.59699*log X < log (F*D:ℕ) + 68.4*log 2 ∧
      166904.9*log X ≤ 271162*log (F*D:ℕ) + 22515458*log 2 ∧
      0.6641*log X < log (F*D:ℕ) + 0.257*log (H*T:ℕ) + 72.3*log 2)
    (wide : enough X H F T) : s<H^9*D := by
  have pos : 0<H := by omega
  have h := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤H by exact_mod_cast hp)
  have t := log_nonneg (show (1:ℝ)≤T by exact_mod_cast tp)
  have f := log_nonneg (show (1:ℝ)≤F by exact_mod_cast fp)
  push_cast at l
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at l
  obtain ⟨a,b,c⟩ := l
  have goal : (s:ℝ)<(H:ℝ)^9*D := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat]
    rcases wide with i|j|k
    · have z := log_le_log (by positivity : (0:ℝ)<2^100*(F:ℝ))
        (show 2^100*(F:ℝ)≤(H:ℝ)^10 by exact_mod_cast i)
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at z
      norm_num only [Nat.cast_ofNat] at z
      linarith only [a,u,f,z,log_two_gt_d9]
    · have z := log_le_log (by positivity : (0:ℝ)<2^5338*(F:ℝ)^54)
        (show 2^5338*(F:ℝ)^54≤X by exact_mod_cast j)
      rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at z
      norm_num only [Nat.cast_ofNat] at z
      linarith only [b,u,h,f,z,log_two_lt_d9,log_three_gt_d9]
    have z := log_le_log (by positivity : (0:ℝ)<2^1320*(F:ℝ)^15*(T:ℝ)^4)
      (show 2^1320*(F:ℝ)^15*(T:ℝ)^4≤X by exact_mod_cast k)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith only [c,u,h,f,t,z,log_two_lt_d9,log_three_gt_d9]
  exact_mod_cast goal

theorem small {x y z : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lt' : x<z)
    (same' : ∀ i<3, (x+i).primeFactors=(z+i).primeFactors)
    (div' : ∀ i<3, x+i∣z+i) (gap : 2*(z-x)=x*(x+1)*(x+2)*s)
    (hp : 3≤H) (sub : H∣highPart (x+1) (z+1))
    (p : highPart (x+1) (y+1)=H*T) (e : tenExcess (x+1) (y+1)=F*D)
    (wide : enough (x+1) H F T) : s<H^9*D := by
  have ep := tenExcess_pos (X:=x+1) (by omega : 0<y+1)
  rw [e] at ep
  have fp := Nat.pos_of_mul_pos_right ep
  have dp := Nat.pos_of_mul_pos_left ep
  have tp := Nat.pos_of_mul_pos_left (show 0<H*T by rw [←p];exact highPart_pos _ _)
  have sp := (FinePair.excess_multiplier lt' same' div' gap).1
  rcases le_or_gt (2^49) (x+1) with high|low
  · have l := lower lt same div high
    dsimp only at l
    rw [p,e] at l
    exact compare hp fp tp dp sp (upper lt' same' div' gap high sub) l wide
  have hh : 2^100≤H^10 := by
    rcases wide with i|j|k
    · exact (Nat.le_mul_of_pos_right _ fp).trans i
    · have h := (Nat.le_mul_of_pos_right _ (Nat.pow_pos fp)).trans j
      omega
    have h := (Nat.le_mul_of_pos_right _ (Nat.pow_pos fp)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos tp)).trans k)
    omega
  have base : 2^10≤H := (Nat.pow_le_pow_iff_left (by decide : 10≠0)).mp
    (by rw [←pow_mul];exact hh)
  have cap := (Excess.heights lt' same' div' sp gap).2.1
  apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
  calc
    _ < 2^155*(x+1)^3 := cap
    _ ≤ 2^155*(2^49)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low.le _)
    _ ≤ ((2^10)^9)^5 := by decide +kernel
    _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_left base 9).trans
      (Nat.le_mul_of_pos_right _ dp)) _

end SharedExcess

#print axioms SharedExcess.small
end ErdosWoods.Three
