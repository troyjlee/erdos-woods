import Match.FineGap

/-!
# The excess above the tenth-power cap

The least positive E such that Y divides E X¹⁰ is Y / gcd(Y,X¹⁰).
The estimates below allow any positive multiple of this E.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Benelux Benelux.Shared Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

/-- In the smaller-numerator case, retaining R in the denominator
yields the exponent 16/5. -/
theorem high_small {X E C h n k R : ℕ}
    (ep : 0<E) (_cp : 0<C) (np : 0<n) (kp : 0<k) (rp : 0<R)
    (u : R≤n^4) (v : C≤R+2*k) (w : k*C*n≤16*E)
    (z : X^2*R≤3*E*C*h^3) (a : h≤2*C^2*n) :
    X^5 < 2^70*E^16 := by
  have cn : C*n≤16*E := by
    calc
      _ = 1*C*n := by ring
      _ ≤ k*C*n := by gcongr;exact kp
      _ ≤ _ := w
  suffices X^10 < 2^140*E^32 by
    by_contra! bad
    have d := Nat.pow_le_pow_left bad 2
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at d
    exact this.not_ge d
  rcases le_or_gt C (2*R) with low|high
  · have c5 : C^5 ≤ 2^17*E^4 := by
      calc
        _ = C*C^4 := by ring
        _ ≤ 2*R*C^4 := by gcongr
        _ ≤ 2*n^4*C^4 := by gcongr
        _ = 2*(C*n)^4 := by ring
        _ ≤ 2*(16*E)^4 := by gcongr
        _ = _ := by ring
    have x2 : X^2 ≤ 6*E*h^3 := by
      apply le_of_mul_le_mul_right _ rp
      calc
        _ ≤ _ := z
        _ ≤ 3*E*(2*R)*h^3 := by gcongr
        _ = _ := by ring
    have hh : h≤32*C*E := by
      calc
        _ ≤ _ := a
        _ = 2*C*(C*n) := by ring
        _ ≤ 2*C*(16*E) := by gcongr
        _ = _ := by ring
    calc
      _ = (X^2)^5 := by ring
      _ ≤ (6*E*h^3)^5 := by gcongr
      _ ≤ (6*E*(32*C*E)^3)^5 := by gcongr
      _ = 6^5*32^15*E^20*(C^5)^3 := by ring
      _ ≤ 6^5*32^15*E^20*(2^17*E^4)^3 := by gcongr
      _ = (6^5*2^126)*E^32 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have hh : h≤128*E := by
    calc
      _ ≤ _ := a
      _ = 2*C*C*n := by ring
      _ ≤ 2*(4*k)*C*n := by gcongr;omega
      _ = 8*(k*C*n) := by ring
      _ ≤ 8*(16*E) := by gcongr
      _ = _ := by ring
  have ce : C ≤ 16*E := (Nat.le_mul_of_pos_right C np).trans cn
  have x2 : X^2≤3*16*128^3*E^5 := by
    calc
      _ ≤ X^2*R := Nat.le_mul_of_pos_right _ rp
      _ ≤ _ := z
      _ ≤ 3*E*(16*E)*(128*E)^3 := by gcongr
      _ = _ := by ring
  calc
    _ = (X^2)^5 := by ring
    _ ≤ (3*16*128^3*E^5)^5 := by gcongr
    _ = (3*16*128^3)^5*E^25 := by ring
    _ ≤ (3*16*128^3)^5*E^32 := by gcongr;omega
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)


variable {x y s E : ℕ}

namespace FinePair

private theorem log_budget (ep : 0<E) (Y : ℕ) :
    (∑ p∈Y.primeFactors, (E.factorization p : ℝ)*log p) ≤ log E := by
  rw [log_sum ep]
  calc
    _ ≤ ∑ p∈Y.primeFactors ∪ E.primeFactors, (E.factorization p : ℝ)*log p := by
      apply sum_le_sum_of_subset_of_nonneg subset_union_left
      intro p hp miss
      have pr := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left miss)
      exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast pr.one_le))
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro p _ miss
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at miss
      simp [miss]

/-- Truncate each larger valuation at ten times the smaller one.
Only the removed part is charged to E. -/
theorem center_excess {X Y a b r : ℕ} (hx : 0<X) (hy : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (fit : Fits 1 a b r)
    (cap : Y∣E*X^10) (ep : 0<E) :
    r*log Y + a*log (rad X) ≤ (a+(r:ℝ))*log X+b*allRepeated 8 Y+r*log E := by
  have clip (u v e : ℕ) (hu : 1≤u) (le : v≤e+10*u) :
      r*v+a ≤ (a+r)*u+b*min (v-1) 8+r*e := by
    have z := fit u (min v (10*u)) hu (by omega)
    calc
      _ ≤ r*(min v (10*u)+e)+a := by gcongr;omega
      _ = r*min v (10*u)+a+r*e := by ring
      _ ≤ (a+r)*u+b*min (min v (10*u)-1) 8+r*e := Nat.add_le_add_right z _
      _ ≤ _ := by gcongr;exact min_le_left _ _
  have term (p : ℕ) (hp : p∈Y.primeFactors) :
      r*((Y.factorization p:ℝ)*log p)+a*log p ≤
        (a+(r:ℝ))*((X.factorization p:ℝ)*log p)+
        b*((min (Y.factorization p-1) 8:ℕ)*log p)+
        r*((E.factorization p:ℝ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (same.symm.subset hp)
    have le := (Nat.factorization_le_iff_dvd hy.ne'
      (mul_ne_zero ep.ne' (pow_ne_zero _ hx.ne'))).mpr cap p
    rw [Nat.factorization_mul ep.ne' (pow_ne_zero _ hx.ne'),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    have z := clip _ _ _ (pr.factorization_pos_of_dvd hx.ne' dv) le
    have w := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr z)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
    simp only [Nat.cast_add,Nat.cast_mul] at w
    linarith only [w]
  have total := sum_le_sum term
  simp only [sum_add_distrib,←mul_sum,←log_sum hy] at total
  rw [log_rad_sum,log_sum hx,same]
  exact total.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (log_budget ep Y) (Nat.cast_nonneg _)))

private theorem major_excess (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣E*(x+1)^10) (ep : 0<E) (big : 3*2^72≤y) (wide : 5^11*(x+2)≤y) :
    2246283882913*log ((y:ℝ)+1) ≤
      7991135380393*log ((x:ℝ)+1) +
      17568407000000 + 238776749463*log E := by
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) big,big⟩
  have upper := Rates.estimate ready valid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,rates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := center_excess (by omega) (by omega) (same 1 (by decide)) unitalFits cap ep
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

private theorem middle_excess (hx : 0<x)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (cap : y+1∣E*(x+1)^10) (ep : 0<E) (big : 3*2^41≤y) (wide : 5^11*(x+2)≤y) :
    243655097303*log ((y:ℝ)+1) ≤ 925482708448*log ((x:ℝ)+1) +
      1336705000000 + 26883939175*log E := by
  have ready : Row.Ready y (Thousand.catalog .n8).cut := ⟨big,le_trans (by decide) big⟩
  have upper := Rates.estimate ready shortValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,shortRates,Thousand.catalog,Thousand.shape8] at upper
  obtain ⟨mid,all⟩ := same_radicals hx (by omega : 0<y) same
  rw [←mid,←all,log_split hx] at upper
  have w := center_excess (by omega) (by omega) (same 1 (by decide)) shortFits cap ep
  norm_num only [Nat.cast_succ,Nat.cast_ofNat] at w
  rcases ends hx same wide with ⟨z,rep⟩|⟨z,rep⟩ <;>
    linarith only [w,upper,z,rep,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]

theorem excess_band (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E) :
    9*log 2 ≤ log ((x:ℝ)+1) ∧
    ((log ((y:ℝ)+1) ≤ 27*log 2+log ((x:ℝ)+1)) ∨
     (log ((y:ℝ)+1) ≤ 43*log 2) ∨
     (log ((y:ℝ)+1) ≤ 74*log 2 ∧
      243655097303*log ((y:ℝ)+1) ≤ 925482708448*log ((x:ℝ)+1) +
        1336705000000 + 26883939175*log E) ∨
     2246283882913*log ((y:ℝ)+1) ≤ 7991135380393*log ((x:ℝ)+1) +
       17568407000000 + 238776749463*log E) := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! bad
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have lo := dividing_start hx lt same l (div 1 (by decide)) (div 2 (by decide))
  constructor
  · have b := log_le_log (by positivity : (0:ℝ)<2^9) (show (2:ℝ)^9≤x+1 from
      by exact_mod_cast (show 2^9≤x+1 by omega))
    rwa [log_pow,Nat.cast_ofNat] at b
  rcases lt_or_ge y (5^11*(x+2)) with close|wide
  · have h := log_le_log (by positivity : (0:ℝ)<y+1)
      (show (y:ℝ)+1≤2^27*(x+1) by exact_mod_cast (show y+1≤2^27*(x+1) by omega))
    left
    rwa [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h
  right
  rcases lt_or_ge y (3*2^41) with low|big
  · left
    have h := log_centre_cut low
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,log_two_gt_d9,log_three_lt_d9]
  right
  rcases lt_or_ge y (3*2^72) with cut|high
  · refine .inl ⟨?_,middle_excess hx same cap ep big wide⟩
    have h := log_centre_cut cut
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,log_two_gt_d9,log_three_lt_d9]
  exact .inr (major_excess hx same cap ep high wide)

open private multiplier from Match.FineGap

theorem excess_multiplier (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    0<s ∧ log s + 3*log ((x:ℝ)+1) ≤ log ((y:ℝ)+1)+log 2+1/200 := by
  have l : x∣y := div 0 (by decide)
  have hx : 0<x := by
    by_contra! bad
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  refine ⟨?_,multiplier (dividing_start hx lt same l (div 1 (by decide))
    (div 2 (by decide))) lt gap⟩
  by_contra! bad
  rw [show s=0 by omega,mul_zero] at gap
  omega

theorem excess_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (lower : (x+1)^73<2^37*(y+1)^19*E^8) :
    1000*log ((x:ℝ)+1) < 46487*log 2+1853*log E := by
  obtain ⟨bot,band⟩ := excess_band lt same div cap ep
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have down := log_lt_log (by positivity : (0:ℝ)<((x:ℝ)+1)^73)
    (show ((x:ℝ)+1)^73<2^37*((y:ℝ)+1)^19*(E:ℝ)^8 by exact_mod_cast lower)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow] at down
  norm_num only [Nat.cast_ofNat] at down
  rcases band with hi|hi|⟨hi,_⟩|hi <;>
    linarith only [bot,hi,budget,down,log_two_gt_d9]

end FinePair

theorem high_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (lower : (x+1)^73<2^37*(y+1)^19*E^8) :
    x+1 < 2^47*E^2 := by
  have h := FinePair.excess_cost lt same div cap ep lower
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have goal : (x:ℝ)+1 < 2^47*(E:ℝ)^2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [h,budget,log_two_gt_d9]
  exact_mod_cast goal

theorem high_gap (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    s^16 < 2^216*(x+1)^9*E^2 := by
  obtain ⟨pos,mul⟩ := FinePair.excess_multiplier lt same div gap
  obtain ⟨bot,band⟩ := FinePair.excess_band lt same div cap ep
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have goal : (s:ℝ)^16 < 2^216*((x:ℝ)+1)^9*(E:ℝ)^2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    rcases band with hi|hi|⟨cut,med⟩|hi
    · linarith only [hi,bot,mul,budget,log_two_gt_d9]
    · linarith only [hi,bot,mul,budget,log_two_gt_d9]
    · linarith only [cut,med,bot,mul,budget,log_two_gt_d9]
    · linarith only [hi,bot,mul,budget,log_two_gt_d9]
  exact_mod_cast goal

theorem high_cost_gap (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣E*(x+1)^10) (ep : 0<E)
    (lower : (x+1)^73<2^37*(y+1)^19*E^8)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    s < 2^39*E^2 := by
  have h := FinePair.excess_cost lt same div cap ep lower
  obtain ⟨pos,mul⟩ := FinePair.excess_multiplier lt same div gap
  obtain ⟨bot,band⟩ := FinePair.excess_band lt same div cap ep
  have budget := log_nonneg (show (1:ℝ)≤E by exact_mod_cast ep)
  have goal : (s:ℝ) < 2^39*(E:ℝ)^2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    rcases band with hi|hi|⟨cut,med⟩|hi
    · linarith only [hi,bot,mul,budget,log_two_gt_d9]
    · linarith only [hi,bot,mul,budget,log_two_gt_d9]
    · linarith only [cut,med,mul,budget,log_two_gt_d9]
    · linarith only [hi,mul,h,budget,log_two_gt_d9]
  exact_mod_cast goal

#print axioms high_small
#print axioms high_cost
#print axioms high_gap
#print axioms high_cost_gap
end ErdosWoods.Three
