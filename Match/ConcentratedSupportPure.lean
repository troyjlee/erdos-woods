import Match.ConcentratedSupportTripled
import Match.ConcentratedSupportEndpoints

/-!
# Square endpoints with a repeated centre cofactor

For X=P qᵐ, P³ dividing V, a square endpoint gives X<8s².
If m≥2 then every simple prime of X reaches at least four copies in
Y. The index-sixteen rows with three centre repeats now suffice.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Finset Real
namespace ConcentratedSupport

def pureRates : Rates :=
  ⟨97,100,21445825744345,18196934523090,1826718536015,4018495642131,
    57776027370020,31370315679427,11,3,true⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem pureValid : pureRates.Valid (Thousand.catalog .n16) := by decide +kernel

private theorem paid_radical {X Y : ℕ} (xp : 0<X) (yp : 0<Y)
    (same : X.primeFactors=Y.primeFactors) (dvd : X∣Y)
    (lift : ∀ p : ℕ, p.Prime → X.factorization p=1 → 4≤Y.factorization p) :
    2*18196934523090*log (rad X) ≤ 14178438880959*log X + 8036991284262*allRepeated 3 Y := by
  have term (p : ℕ) (hp : p∈X.primeFactors) :
      2*18196934523090*log p ≤
        14178438880959*((X.factorization p:ℝ)*log p)+
        8036991284262*((min (Y.factorization p-1) 3:ℕ)*log p) := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have hu := pr.factorization_pos_of_dvd xp.ne' dv
    have cap := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr dvd p
    have up := lift p pr
    have loc : 2*18196934523090≤14178438880959*X.factorization p+
        8036991284262*min (Y.factorization p-1) 3 := by omega
    have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr loc)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ)≤p))
    norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at d
    linarith only [d]
  have t := sum_le_sum term
  unfold allRepeated
  rw [←same]
  simpa only [sum_add_distrib,←mul_sum,←log_sum xp,←log_rad_sum X] using t

variable {x y P q a z s : ℕ}
theorem small_square_cost (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (sq : x+1<8*s^2)
    (lift : ∀ p : ℕ, p.Prime → (x+1).factorization p=1 → 4≤(y+1).factorization p) :
    x+1<2^46 := by
  by_contra! big
  obtain ⟨lo,wide⟩ := large_of_centre lt same div gap (by omega)
  have hx : 0<x := by omega
  have ready : Row.Ready y (Thousand.catalog .n16).cut := ⟨le_trans (by decide) lo,lo⟩
  have upper := Rates.estimate ready pureValid (rowTransfer.height.rows.six _ y ready)
  norm_num [Rates.fee,Rates.marked,pureRates,Thousand.catalog,Thousand.shape16] at upper
  obtain ⟨central,all⟩ := same_radicals hx (hx.trans lt) same
  rw [←central,←all,log_split hx] at upper
  have mid := paid_radical (by omega) (by omega) (same 1 (by decide)) (div 1 (by decide)) lift
  norm_num only [Nat.cast_succ] at mid
  obtain ⟨sp,mul⟩ := FinePair.excess_multiplier lt same div gap
  have a := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
    (show (x:ℝ)+1<8*(s:ℝ)^2 by exact_mod_cast sq)
  rw [log_mul (by positivity) (by positivity),show (8:ℝ)=2^3 by norm_num,log_pow,log_pow] at a
  have b := log_le_log (by positivity : (0:ℝ)<2^46)
    (show (2:ℝ)^46 ≤(x:ℝ)+1 by exact_mod_cast big)
  rw [log_pow] at b
  norm_num only [Nat.cast_ofNat] at a b
  rcases FinePair.ends hx same wide with ⟨left,right⟩|⟨left,right⟩ <;>
    linarith only [left,right,upper,mid,mul,a,b,log_two_gt_d9,log_two_lt_d9,
      log_three_gt_d9,log_five_gt_d9]

theorem prime_power_side (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (split : x+1=P*q^a)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) (pr : q.Prime) :
    x+1<8*s*P^2 := by
  obtain ⟨st,lo⟩ := gap_floor lt same div gap
  obtain ⟨tp,hit⟩ := endpoint_unit lt (div 1 (by decide)) form
  have zp : 1≤z := by by_contra! bad;rw [show z=0 by omega] at tp;norm_num at tp
  have eq : (z-1)*(z+1)=z^2-1 := by
    have h := congrArg (fun t => t*(z+1)) (Nat.sub_add_cancel zp)
    have e : (z-1)*(z+1)+1=z^2 := by linarith only [h]
    omega
  have d : q^a∣(z-1)*(z+1) := by
    rw [eq]
    exact dvd_trans (split ▸ dvd_mul_left (q^a) P : q^a∣x+1) hit
  obtain ⟨A,B,am,bp,ab⟩ := Nat.dvd_mul.mp d
  have small : A≤2 ∨ B≤2 := by
    obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow pr).mp (ab ▸ dvd_mul_right A B : A∣q^a)
    obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow pr).mp (ab ▸ dvd_mul_left B A : B∣q^a)
    have t : q^(min i j)∣2 := by
      have e := (pow_dvd_pow q (min_le_left i j)).trans (ei ▸ am : q^i∣z-1)
      have f := (pow_dvd_pow q (min_le_right i j)).trans (ej ▸ bp : q^j∣z+1)
      exact (show z+1-(z-1)=2 by omega) ▸ Nat.dvd_sub f e
    have le := Nat.le_of_dvd (by decide : 0<2) t
    rcases le_total i j with h|h
    · left; rwa [min_eq_left h,←ei] at le
    right; rwa [min_eq_right h,←ej] at le
  have cost {N b : ℕ} (e : x+1=N*(P*b)) (sm : b≤2)
      (root : N∣z-1 ∨ N∣z+1) : x+1<8*s*P^2 := by
    have bound := root_factor lt st lo gap (by decide : 2≤2) form e
      (root.imp_right fun u => ⟨rfl,u⟩)
    have side : x+1<2*s*(P*b)^2 := by
      calc
        _ = N*(P*b) := e
        _ < 2*s*(P*b)*(P*b) := Nat.mul_lt_mul_of_pos_right bound
          (Nat.pos_of_mul_pos_left (by omega : 0<N*(P*b)))
        _ = _ := by ring
    apply side.trans_le
    calc
      _ ≤ 2*s*(P*2)^2 := by gcongr
      _ = _ := by ring
  rcases small with sa|sb
  · exact cost (show x+1=B*(P*A) by rw [split,←ab];ring) sa (.inr bp)
  exact cost (show x+1=A*(P*B) by rw [split,←ab];ring) sb (.inl am)

end ConcentratedSupport
open ConcentratedSupport
variable {x y P q m z : ℕ}

/-- Even when P is composite, P³ dividing the quotient and a square
at either endpoint force a prime-power cofactor to be prime. -/
theorem square_endpoint_prime_cofactor (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^46≤x+1)
    (shape : x+1=P*q^m) (paid : (x+1)*P^3∣y+1)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) (pr : q.Prime) :
    m=1 := by
  by_contra bad
  have hx : 0<x := by omega
  obtain ⟨s,lo,gap⟩ := Benelux.Shared.dividing_gap_1155 (by omega) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  have side := prime_power_side lt same div gap shape form pr
  have d := triple_gap lt (by omega) gap (show P∣x+1 from ⟨q^m,shape⟩)
    ((mul_dvd_mul_left _ (pow_dvd_pow _ (by decide : 2≤3))).trans paid)
  have ps := Nat.le_of_dvd (by omega : 0<s-2) d
  have sq : x+1<8*s^2 := by
    rw [pow_two s,←mul_assoc]
    exact side.trans_le (Nat.mul_le_mul_left _ (by omega))
  apply large.not_gt
  apply small_square_cost lt same div gap sq
  intro r hr one
  have dx := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
  have dp : r∣P := by
    rw [shape] at dx
    apply (hr.dvd_mul.mp dx).resolve_right
    intro d
    have low : 2≤m := by
      by_contra! h
      rw [show m=0 by omega,pow_zero] at d
      exact hr.not_dvd_one d
    have sq : r^2∣x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right
        ((pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow d) 2).trans (pow_dvd_pow _ low)) _
    have := (hr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp sq
    omega
  apply (hr.pow_dvd_iff_le_factorization (by omega : y+1≠0)).mp
  rw [show r^4=r*r^3 by ring]
  exact (Nat.mul_dvd_mul dx (pow_dvd_pow_of_dvd dp _)).trans paid

theorem square_endpoint_pure {p e j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (large : 2^46≤x+1)
    (hp : p.Prime) (hq : q.Prime) (shape : x+1=p^e*q^m)
    (v : y+1=(x+1)*p^j)
    (form : y=x*z^2 ∨ y+2=(x+2)*z^2) :
    m=1 := by
  obtain ⟨s,lo,gap⟩ := Benelux.Shared.dividing_gap_1155 (by omega) lt same
    (div 0 (by decide)) (div 1 (by decide)) (div 2 (by decide))
  have g : 2*p^j+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<x+1)
    have t : s-2+2=s := by omega
    linarith only [v,gap,Nat.sub_add_cancel lt.le,congrArg (fun a => a*(x+1)) t]
  have g₁ : (x+1)^2≤p^j := by
    have h := Nat.mul_le_mul_left (s-2) (show 1≤(x+1)^2 by exact Nat.pow_pos (by omega))
    have e := congrArg (fun a => a*(x+1)^2) (show s-2+2=s by omega)
    linarith only [h,e,g]
  have fac : p^e∣x+1 := ⟨q^m,shape⟩
  have ple := Nat.le_of_dvd (by omega : 0<x+1) fac
  have two : (p^e)^2≤p^j := (Nat.pow_le_pow_left ple 2).trans g₁
  have dp : (p^e)^2∣p^j := by
    rw [←pow_mul] at two ⊢
    exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp two)
  have d := triple_gap lt (by omega) gap fac
    ((mul_dvd_mul_left (x+1) dp).trans (dvd_of_eq v.symm))
  have ps := Nat.le_of_dvd (by omega : 0<s-2) d
  have h : (p^e)^3≤p^j := by
    have n := Nat.mul_le_mul_left (s-2) (show 1≤(x+1) by omega)
    have k := Nat.mul_le_mul_left (s-2) (show 3*(x+1)≤(x+1)^2 by
      nlinarith [Nat.mul_le_mul_right (x+1) (show 3≤x+1 by omega)])
    have t := congrArg (fun a => a*(x+1)^2) (show s-2+2=s by omega)
    rw [pow_succ]
    exact (Nat.mul_le_mul ps ple).trans (by linarith only [n,k,t,g,Nat.zero_le ((x+1)^2)])
  refine square_endpoint_prime_cofactor lt same div large shape ?_ form hq
  rw [v,←pow_mul]
  rw [←pow_mul] at h
  exact mul_dvd_mul_left _ (pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp h))

#print axioms square_endpoint_prime_cofactor
#print axioms square_endpoint_pure
end ErdosWoods.Three
