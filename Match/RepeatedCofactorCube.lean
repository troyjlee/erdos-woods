import Match.RepeatedCofactor

/-! # A cubeful neutral cofactor forces a small centre -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real
open ConcentratedSupport
namespace RepeatedCofactor

def cubeRates : Rates :=
  ⟨1,0,102963839285,104166666670,8093318240,20833333334,
    466763168755,258972326586,11,5,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem cubeValid : cubeRates.Valid (Thousand.catalog .n16) := by decide +kernel

private theorem paid_radical {X Y : ℕ} (xp : 0<X) (yp : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (dvd : X∣Y)
    (lift : ∀ p : ℕ, p.Prime → p∣X → X.factorization p≤2 → 6≤Y.factorization p) :
    3*104166666670*log (rad X) ≤ 62500000002*log X + 62500000002*allRepeated 5 Y := by
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      3*104166666670*log p ≤
        62500000002*((X.factorization p:ℝ)*log p)+
        62500000002*((min (Y.factorization p-1) 5:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have cap := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr dvd p
    have up := lift p pr dv
    have loc : 3*104166666670≤62500000002*X.factorization p+
        62500000002*min (Y.factorization p-1) 5 := by omega
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr loc)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p))
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
    linarith only [d]
  have t := sum_le_sum term
  unfold allRepeated
  rw [←same]
  simpa only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X] using t

variable {x y P q a z s : ℕ}
theorem cube_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (lift : ∀ p : ℕ, p.Prime → p∣x+1 → (x+1).factorization p≤2 → 6≤(y+1).factorization p) :
    x+1<2^54 := by
  by_contra! big
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready cubeValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,cubeRates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have mid := paid_radical (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide)) lift
  norm_num only [Nat.cast_succ] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have low := log_floor (gap_floor lt same div gap).2
  have b := log_le_log (by positivity : (0:ℝ)<2^54)
    (show (2:ℝ)^54 ≤(x:ℝ)+1 by exact_mod_cast big)
  rw [log_pow] at b
  norm_num only [Nat.cast_ofNat] at b
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,low,b,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

end RepeatedCofactor
open RepeatedCofactor
variable {x y p e q m : ℕ}

/-- At a large centre, a prime power with a tenfold jump cannot leave
behind a cube or a higher power, even of a composite integer. -/
theorem selected_cofactor_le_two (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^54≤x+1) (hp : p.Prime)
    (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p) :
    m≤2 := by
  by_contra! hi
  obtain ⟨s,_,gap,_⟩ := high_data lt same div
  apply high.not_gt
  apply cube_cost lt same div gap
  intro r hr hit dr

  · have pos := hr.factorization_pos_of_dvd (by omega : x+1≠0) hit
    rw [shape] at hit
    rcases hr.dvd_mul.mp hit with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d)
      subst r
      omega
    have qd : r^3∣x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow d) _).trans
        (pow_dvd_pow _ hi)) _
    have := (hr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp qd
    omega

#print axioms selected_cofactor_le_two
end ErdosWoods.Three
