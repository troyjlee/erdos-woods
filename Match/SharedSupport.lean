import Match.RepeatedCofactorSmall
import Match.Neutral

/-! # The cost of sharing every center prime with the quotient -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders
open Real Finset ConcentratedSupport RepeatedCofactor
open private rad_le from Three.BeneluxGap

variable {x y s V : ℕ}

theorem shared_radical (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (v : y+1=(x+1)*V)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (shared : ∀ r : ℕ, r.Prime → r∣x+1 → r∣V) :
    highPart (x+1) (y+1)*rad (x+1) ≤ s-2 := by
  obtain ⟨t,lo,gt,pay,_⟩ := high_data lt same div
  have h := Nat.eq_of_mul_eq_mul_left
    (show 0<x*(x+1)*(x+2) from by have := (gap_floor lt same div gap).1;positivity)
    (gap.symm.trans gt)
  subst t
  let P := highPart (x+1) (y+1)
  obtain ⟨u,eq⟩ := pay
  change s-2=P^2*u at eq
  rw [eq,sq,mul_assoc]
  apply Nat.mul_le_mul_left
  have pos : 0<P*(P*u) := by rw [←mul_assoc,←sq,←eq];omega
  apply rad_le (Nat.pos_of_mul_pos_left pos)
  intro r hr hit
  rcases (hr.dvd_mul.mp (show r∣P*(P*u) by
    rw [←mul_assoc,←sq,←eq]
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (shared _ hr hit) 2)).mpr
    rw [Excess.form lt v (by omega) gap]
    exact dvd_mul_of_dvd_right (hit.trans (dvd_pow_self _ (by decide : 2≠0))) _)) with a|b
  · exact dvd_mul_of_dvd_left a _
  exact b

private theorem two_copies {Y : ℕ}
    (triple : ∀ p : ℕ, p.Prime → p∣Y → 3≤Y.factorization p) :
    2*log (rad Y) ≤ allRepeated 3 Y := by
  rw [log_rad_sum,mul_sum,allRepeated]
  apply sum_le_sum
  intro p mem
  obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp mem
  have z := triple p hp d
  have le : 2≤min (Y.factorization p-1) 3 := by omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le)
    (log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ)≤p))

theorem match_shared_triples (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (v : y+1=(x+1)*V)
    (shared : ∀ r : ℕ, r.Prime → r∣x+1 → r∣V)
    (triple : ∀ r : ℕ, r.Prime → r∣y+1 → 3≤(y+1).factorization r) :
    x+1<2^40 := by
  by_contra! big
  obtain ⟨s,low,gap,_⟩ := high_data lt same div
  have ub := shared_radical lt same div v gap shared
  have ps := match_high_split lt same div
  have r3 : 3*rad (x+1)≤s := (Nat.mul_le_mul_right _ ps.1).trans (ub.trans (Nat.sub_le _ _))
  have rp : 0<rad (x+1) :=
    Finset.prod_pos fun _ m => (Nat.prime_of_mem_primeFactors m).pos
  have rm := log_le_log (by positivity : (0:ℝ)<3*(rad (x+1):ℝ))
    (show (3:ℝ)*rad (x+1)≤s by exact_mod_cast r3)
  rw [log_mul (by positivity) (by positivity)] at rm
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n32).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready localValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,localRates,Thousand.catalog,Thousand.shape32] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have mid := two_copies triple
  rw [←central] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have high := log_le_log (by positivity : (0:ℝ)<2^40)
    (show (2:ℝ)^40≤(x:ℝ)+1 by exact_mod_cast big)
  rw [log_pow,Nat.cast_ofNat] at high
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9,rm,high,log_floor low]

#print axioms match_shared_triples
end ErdosWoods.Three
