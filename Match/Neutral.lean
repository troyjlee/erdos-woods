import Match.TwoOrders

/-! # Primes missing from the center quotient -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 600
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real
variable {x y s V : ℕ}

namespace ConcentratedSupport

theorem neutral_bound {B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 3*2^72 ≤ y) (wide : 5^11*(x+2)≤y)
    (bp : 0<B) (cost : log (rad (x+1)) ≤ log s + log B)
    (one : log (singlePart (y+1))≤log B) :
    (x+1)^8<2^464*B^17 := by
  by_contra! high
  have h := log_le_log (by positivity : (0:ℝ)<2^464*(B:ℝ)^17)
    (show (2:ℝ)^464*(B:ℝ)^17≤((x:ℝ)+1)^8 by exact_mod_cast high)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hx : 0<x := Nat.pos_of_ne_zero (by
    intro e
    have l : x∣y := div 0 (by decide)
    rw [e,zero_dvd_iff] at l
    omega)
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have single := log_split_single (y+1)
  rw [←central] at single
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have ns := log_nonneg (show (1:ℝ) ≤ s by exact_mod_cast sp)
  have nb := log_nonneg (show (1:ℝ)≤B by exact_mod_cast bp)
  have lo := log_floor (gap_floor lt same div gap).2
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,single,cost,mul,lo,h,ns,nb,one,log_centre_nonneg x,
      log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_five_gt_d9]

end ConcentratedSupport
open private rad_le from Three.BeneluxGap

/-- B may be the squarefree product of all primes of X missing from V. -/
theorem match_neutral {x y V B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (v : y+1=(x+1)*V) (bp : 0<B)
    (cover : ∀ p : ℕ, p.Prime → p∣x+1 → p∣V ∨ p∣B) :
    (x+1)^8<2^464*B^17 := by
  rcases lt_or_ge (x+1) (2^25) with small|large
  · exact (Nat.pow_lt_pow_left small (by decide : 8≠0)).trans_le
      (le_trans (by decide : ((2:ℕ)^25)^8≤2^464) (Nat.le_mul_of_pos_right _ (Nat.pow_pos bp)))
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have sp : 0<s-2 := by omega
  have u := Excess.form lt v (by omega) gap
  have cost : rad (x+1)≤(s-2)*B := by
    apply rad_le (by positivity)
    intro p hp dx
    rcases cover p hp dx with d|d
    · apply dvd_mul_of_dvd_left
      apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right d 2)).mpr
      rw [u]
      exact dvd_mul_of_dvd_right (dx.trans (dvd_pow_self _ (by decide : 2≠0))) _
    exact dvd_mul_of_dvd_right d _
  have one : singlePart (y+1)≤B := by
    have sub : (y+1).primeFactors.filter (fun p => (y+1).factorization p=1) ⊆ B.primeFactors := by
      intro p mem
      obtain ⟨pr,one⟩ := Finset.mem_filter.mp mem
      have hp := Nat.prime_of_mem_primeFactors pr
      have dx := Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset pr)
      refine hp.mem_primeFactors ((cover p hp dx).resolve_left ?_) bp.ne'
      intro d
      have le := (hp.pow_dvd_iff_le_factorization (by omega : y+1≠0)).mp
        (show p^2∣y+1 by rw [v,sq]; exact Nat.mul_dvd_mul dx d)
      omega
    exact Nat.le_of_dvd bp ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans
      (Nat.prod_primeFactors_dvd _))
  obtain ⟨big,wide⟩ := ConcentratedSupport.large_of_centre lt same div gap large
  apply ConcentratedSupport.neutral_bound lt same div gap big wide bp
  · have rp : 0<rad (x+1) :=
      Finset.prod_pos fun _ m => (Nat.prime_of_mem_primeFactors m).pos
    rw [←log_mul (by positivity) (by positivity)]
    have lm := cost.trans (Nat.mul_le_mul_right B (Nat.sub_le s 2))
    exact log_le_log (by positivity) (by exact_mod_cast lm)
  exact log_le_log (by exact_mod_cast singlePart_pos _) (by exact_mod_cast one)

#print axioms match_neutral
end ErdosWoods.Three
