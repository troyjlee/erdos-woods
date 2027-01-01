import Match.TwoPure
import Match.ConcentratedSupportCut

/-! # The multiplier budget for a repeated centre cofactor -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real
open ConcentratedSupport
namespace RepeatedCofactor

def squareRates : Rates :=
  ⟨96,100,9226856893840,8431200510260,717170216754,1564863645165,
    42266299787702,23893883959295,11,3,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem squareValid : squareRates.Valid (Thousand.catalog .n50) := by decide +kernel

open private log_budget from Match.HighCost

private theorem paid_radical {X Y B : ℕ} (xp : 0<X) (yp : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (dvd : X∣Y)
    (lone : ∀ p : ℕ, p.Prime → X.factorization p=1 → p∣B) (bp : 0<B)
    (lift : ∀ p : ℕ, p.Prime → X.factorization p=1 → 4≤Y.factorization p) :
    2*8431200510260*log (rad X) ≤ 6866336865095*log X + 3129727290330*allRepeated 3 Y + 606882284435*log B := by
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      2*8431200510260*log p ≤
        6866336865095*((X.factorization p:ℝ)*log p)+
        3129727290330*((min (Y.factorization p-1) 3:ℕ)*log p)+606882284435*((B.factorization p:ℝ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have cap := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr dvd p
    have up := lift p pr
    have bup : X.factorization p=1 → 1≤B.factorization p :=
      fun one => pr.factorization_pos_of_dvd bp.ne' (lone p pr one)
    have loc : 2*8431200510260≤6866336865095*X.factorization p+
        3129727290330*min (Y.factorization p-1) 3+606882284435*B.factorization p := by omega
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr loc)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p))
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
    linarith only [d]
  have t := sum_le_sum term
  unfold allRepeated
  rw [←same]
  simp only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X] at t
  linarith only [t,log_budget bp X]

variable {x y P q a z s : ℕ}
theorem square_cost {B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^25≤x+1) (bp : 0<B) (bs : B^2≤s)
    (lone : ∀ p : ℕ, p.Prime → (x+1).factorization p=1 → p∣B)
    (lift : ∀ p : ℕ, p.Prime → (x+1).factorization p=1 → 4≤(y+1).factorization p) :
    535961453212*log ((x:ℝ)+1) + 7322560653371*log s ≤ 165373000000000 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready squareValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,squareRates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have mid := paid_radical (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide)) lone bp lift
  norm_num only [Nat.cast_succ] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have a := log_le_log (by positivity : (0:ℝ)<(B:ℝ)^2)
    (show (B:ℝ)^2≤s by exact_mod_cast bs)
  rw [log_pow] at a
  norm_num only [Nat.cast_ofNat] at a
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,a,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9,log_centre_nonneg x,
      log_nonneg (by exact_mod_cast sp : (1:ℝ) ≤ s)]

#print axioms square_cost
end RepeatedCofactor
end ErdosWoods.Three
