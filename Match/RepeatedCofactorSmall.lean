import Match.RepeatedCofactor

/-! # A repeated cofactor forces a small tenfold-jump part -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real
open ConcentratedSupport
namespace RepeatedCofactor

def localRates : Rates :=
  ⟨96,100,12881774458368,11521442300160,1049435449893,2366204122758,
    46844819980887,26103852426074,11,3,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem localValid : localRates.Valid (Thousand.catalog .n32) := by decide +kernel

private theorem paid_radical {X Y B : ℕ} (bp : 0<B) (bdiv : B∣X) (xp : 0<X) (yp : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (dvd : X∣Y)
    (keep : ∀ p : ℕ, p.Prime → p∣X → B.factorization p≠0 → 4≤Y.factorization p)
    (lift : ∀ p : ℕ, p.Prime → p∣X → X.factorization p=1 → 4≤Y.factorization p) :
    2*11521442300160*log (rad X)+309578313630*log B ≤ 9155238177402*log X + 4732408245516*allRepeated 3 Y := by
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      2*11521442300160*log p+309578313630*((B.factorization p:ℝ)*log p) ≤
        9155238177402*((X.factorization p:ℝ)*log p)+
        4732408245516*((min (Y.factorization p-1) 3:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have cap := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr dvd p
    have up := lift p pr dv
    have lim := (Nat.factorization_le_iff_dvd bp.ne' xp.ne').mpr bdiv p
    have extra := keep p pr dv
    have loc : 2*11521442300160+309578313630*B.factorization p≤9155238177402*X.factorization p+
        4732408245516*min (Y.factorization p-1) 3 := by omega
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr loc)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p))
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
    linarith only [d]
  have t := sum_le_sum term
  unfold allRepeated
  rw [←same]
  have eq : log B = ∑ p∈X.primeFactors, (B.factorization p:ℝ)*log p := by
    rw [log_sum bp]
    apply sum_subset (Nat.primeFactors_mono bdiv xp.ne')
    intro p _ miss
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at miss
    simp [miss]
  simp only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X] at t
  linarith only [eq,t]

variable {x y P q a z s : ℕ}
theorem local_cost_of_height {B : ℕ} (bp : 0<B) (bdiv : B∣x+1) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (lo : 3*2^72 ≤ y) (wide : 5^11*(x+2)≤y)
    (keep : ∀ p : ℕ, p.Prime → p∣x+1 → B.factorization p≠0 → 4≤(y+1).factorization p)
    (lift : ∀ p : ℕ, p.Prime → p∣x+1 → (x+1).factorization p=1 → 4≤(y+1).factorization p) :
    130569362187*log ((x:ℝ)+1) + 10157245789208*log s + 154789156815*log B ≤ 160990000000000 := by
  have hx : 0<x := lt_of_lt_of_le (by decide) (gap_floor lt same div gap).1
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready localValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,localRates,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have mid := paid_radical bp bdiv (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide)) keep lift
  norm_num only [Nat.cast_succ] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

theorem local_cost {B : ℕ} (bp : 0<B) (bdiv : B∣x+1) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25 ≤ x+1)
    (keep : ∀ p : ℕ, p.Prime → p∣x+1 → B.factorization p≠0 → 4≤(y+1).factorization p)
    (lift : ∀ p : ℕ, p.Prime → p∣x+1 → (x+1).factorization p=1 → 4≤(y+1).factorization p) :
    130569362187*log ((x:ℝ)+1) + 10157245789208*log s + 154789156815*log B ≤ 160990000000000 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  exact local_cost_of_height bp bdiv lt same div gap lo wide keep lift

end RepeatedCofactor
end ErdosWoods.Three
