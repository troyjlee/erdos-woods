import Match.ConcentratedSupportPure

/-! # A shorter square endpoint cutoff with nine repeated layers -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 3300
noncomputable section
namespace ErdosWoods.Three.ConcentratedSupport
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real

def ninthRates : Rates :=
  ⟨91,100,8990501433515,8218071780460,702018510653,820410560028,
    40331340919351,22709210890197,11,9,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem ninthValid : ninthRates.Valid (Thousand.catalog .n50) := by decide +kernel

theorem ninth_layers {X Y P : ℕ} (xp : 0<X) (yp : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (fac : P∣X) (paid : X*P^9∣Y) :
    9*log P ≤ 9*(log X-log (rad X)) + allRepeated 9 Y := by
  have pp := Nat.pos_of_dvd_of_pos fac xp
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      9*((P.factorization p:ℝ)*log p)+9*log p ≤
        9*((X.factorization p:ℝ)*log p)+(min (Y.factorization p-1) 9:ℕ)*log p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have cap := (Nat.factorization_le_iff_dvd pp.ne' xp.ne').mpr fac p
    have pow := (Nat.factorization_le_iff_dvd
      (mul_ne_zero xp.ne' (pow_ne_zero _ pp.ne')) yp.ne').mpr paid p
    rw [Nat.factorization_mul xp.ne' (pow_ne_zero _ pp.ne'),Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pow
    have loc : 9*P.factorization p+9≤9*X.factorization p+min (Y.factorization p-1) 9 := by omega
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr loc)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p))
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
    linarith only [d]
  have total := sum_le_sum term
  simp only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X] at total
  have eq : log P = ∑ p∈X.primeFactors, (P.factorization p:ℝ)*log p := by
    rw [log_sum pp]
    apply sum_subset (Nat.primeFactors_mono fac xp.ne')
    intro p _ miss
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at miss
    simp [miss]
  unfold allRepeated
  rw [←same]
  linarith only [total,eq]

variable {x y s P : ℕ}

theorem ninth_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (big : 2^25≤x+1) (fac : P∣x+1) (paid : (x+1)*P^9∣y+1) :
    7283610785080*log s + 7383695040252*log P ≤
      4348242292250*log ((x:ℝ)+1) + 160180000000000 := by
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap big
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n50).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready ninthValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,ninthRates,Thousand.catalog,Thousand.shape50] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have paid' := ninth_layers (by omega) (by omega) (same 1 (by decide)) fac paid
  have mid := log_rad_le (by omega : 0<x+1)
  norm_num only [Nat.cast_succ] at paid' mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,paid',mul,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

theorem ninth_lower (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (fac : P∣x+1) (paid : (x+1)*P^9∣y+1)
    (side : x+1<2*s*(P)^2) :
    x+1<2^208 := by
  have sp := (FinePair.excess_multiplier lt same div gap).1
  have pp := Nat.pos_of_dvd_of_pos fac (by omega)
  rcases lt_or_ge (x+1) (2^25) with low|big
  · omega
  have lo := (gap_floor lt same div gap).2
  have ps := Nat.le_of_dvd (by omega : 0<s-2) (paid_gap lt (by omega) gap fac paid)
  have ld := log_le_log (by positivity : (0:ℝ)<(P:ℝ)^2)
    (show (P:ℝ)^2≤s by exact_mod_cast (show P^2≤s by omega))
  rw [log_pow] at ld
  have lc := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
    (show (x:ℝ)+1<2*s*(P:ℝ)^2 by exact_mod_cast side)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at lc
  have h := ninth_cost lt same div gap big fac paid
  have goal : (x:ℝ)+1<2^208 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num only [Nat.cast_ofNat] at lc ld ⊢
    linarith only [h,lc,ld,log_two_gt_d9]
  exact_mod_cast goal

#print axioms ninth_lower
end ErdosWoods.Three.ConcentratedSupport

namespace ErdosWoods.Three
open ConcentratedSupport

variable {x y P q m z : ℕ}

/-- The cofactor may be any prime power. There is no orientation
restriction on its size relative to the paid part. -/
theorem square_endpoint_cut (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (shape : x+1=P*q^m) (paid : (x+1)*P^9∣y+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) (pr : q.Prime) :
    x+1<2^208 := by
  rcases lt_or_ge (x+1) (2^46) with small|high
  · omega
  have one := square_endpoint_prime_cofactor lt same div high shape
    ((mul_dvd_mul_left _ (pow_dvd_pow _ (by decide : 3≤9))).trans paid) form pr
  rw [one,pow_one] at shape
  obtain ⟨s,lo,gap⟩ := Benelux.Shared.dividing_gap_1155 (by omega) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  obtain ⟨tp,hit⟩ := endpoint_unit lt (div 1 (by decide)) form
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at tp;norm_num at tp
  have eq : (z-1)*(z+1)=z^2-1 := by
    have h := congrArg (fun t => t*(z+1)) (Nat.sub_add_cancel zp)
    have e : (z-1)*(z+1)+1=z^2 := by linarith only [h]
    omega
  have d : q∣(z-1)*(z+1) := by
    rw [eq]
    exact dvd_trans (shape ▸ dvd_mul_left q P : q∣x+1) hit
  have f := root_factor lt (by omega) lo gap (by decide : 2≤2) form
    (shape.trans (mul_comm _ _)) ((pr.dvd_mul.mp d).imp_right fun t => ⟨rfl,t⟩)
  have pp := Nat.pos_of_mul_pos_right (by omega : 0<P*q)
  apply ninth_lower lt same div gap ⟨q,shape⟩ paid
  rw [shape]
  linarith only [Nat.mul_lt_mul_of_pos_left f pp]

/-- A pure first-prime quotient gives the same cutoff without assuming
a valuation jump, or comparing the two prime powers. -/
theorem square_endpoint_pure_cut {p e j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (hq : q.Prime) (shape : x+1=p^e*q^m) (v : y+1=(x+1)*p^j)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) :
    x+1<2^208 := by
  rcases le_total j (e*9) with low|high
  · have cap : y+1∣(x+1)^10 := by
      rw [v,show (x+1)^10=(x+1)*(x+1)^9 by ring]
      apply mul_dvd_mul_left
      exact (pow_dvd_pow p low).trans (by
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (show p^e∣x+1 from ⟨q^m,shape⟩) _)
    have := match_center_ten_small lt same div cap
    omega
  apply square_endpoint_cut lt same div shape _ form hq
  rw [v,←pow_mul]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ high)

#print axioms square_endpoint_cut
#print axioms square_endpoint_pure_cut
end ErdosWoods.Three
