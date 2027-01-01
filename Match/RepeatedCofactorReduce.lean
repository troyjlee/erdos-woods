import Match.RepeatedCofactorCube
import Match.RepeatedCofactorSound

/-! # From a repeated cofactor to the bounded multiplier test -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 900
noncomputable section
namespace ErdosWoods.Three
namespace RepeatedCofactor
open Real ConcentratedSupport

variable {x y p e q m s j : ℕ}

theorem repeated_range (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^200≤x+1)
    (hp : p.Prime) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p)
    (bad : m≠1) (lo : 1155≤s)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (ps : (p^e)^2≤s) :
    x+1<2^307 ∧ s<2^18 := by
  have lone (r : ℕ) (hr : r.Prime) (one : (x+1).factorization r=1) :
      r∣p^e ∧ 4≤(y+1).factorization r := by
    have d := Nat.dvd_of_factorization_pos (by omega : (x+1).factorization r≠0)
    rw [shape] at d
    rcases hr.dvd_mul.mp d with u|u
    · refine ⟨u,?_⟩
      have eq := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow u)
      subst r
      omega
    have low : 2≤m := by
      by_contra! h
      rw [show m=0 by omega,pow_zero] at u
      exact hr.not_dvd_one u
    have sq : r^2∣x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow u) _).trans
        (pow_dvd_pow _ low)) _
    have := (hr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp sq
    omega
  have u := square_cost lt same div gap (by omega) (Nat.pow_pos hp.pos) ps
    (fun p h a => (lone p h a).1) (fun p h a => (lone p h a).2)
  have floor := log_floor lo
  constructor
  · by_contra! big
    have e := log_le_log (by positivity : (0:ℝ)<2^307)
      (show (2:ℝ)^307 ≤(x:ℝ)+1 by exact_mod_cast big)
    rw [log_pow,Nat.cast_ofNat] at e
    linarith only [u,floor,e,log_two_gt_d9]
  by_contra! big
  have e := log_le_log (by positivity : (0:ℝ)<2^200)
    (show (2:ℝ)^200 ≤(x:ℝ)+1 by exact_mod_cast high)
  have f := log_le_log (by positivity : (0:ℝ)<2^18)
    (show (2:ℝ)^18 ≤s by exact_mod_cast big)
  rw [log_pow,Nat.cast_ofNat] at e f
  linarith only [u,e,f,log_two_gt_d9]

theorem reduce (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^200≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p)
    (bad : m≠1) : p<512 ∧ clear p≠true := by
  obtain ⟨s,lo,gap,sqdiv,_⟩ := high_data lt same div
  have le := PowerSpacing.selected_part hp shape sel
  have highsq := Nat.le_of_dvd (by omega : 0<s-2) sqdiv
  have ps := (Nat.pow_le_pow_left le 2).trans (highsq.trans (Nat.sub_le _ _))
  obtain ⟨xhi,shi⟩ := repeated_range lt same div high hp shape sel bad lo gap ps
  have pp := Nat.le_self_pow ep.ne' p
  have tiny : p<512 := by
    by_contra! h
    have := (Nat.pow_le_pow_left (h.trans pp) 2).trans ps
    omega
  refine ⟨tiny,?_⟩
  intro check
  have orient : p^e≤q^m := by
    by_contra! h
    have t := Nat.mul_le_mul_left (p^e) h.le
    rw [←shape,←sq] at t
    omega
  obtain ⟨_,_,j,v⟩ := match_two_pure lt same div (by omega) hp hq ep shape orient
  have g := Excess.form lt v (by omega : 2≤s) gap
  have xl : 2^400≤(x+1)^2 := (by decide : (2:ℕ)^400≤(2^200)^2).trans
    (Nat.pow_le_pow_left high _)
  have vl : 2^400≤p^j := by
    have h := Nat.mul_le_mul_left (s-2) (show 1≤(x+1)^2 from Nat.pow_pos (by omega))
    have e := congrArg (fun a => a*(x+1)^2) (show s-2+2=s by omega)
    linarith only [h,e,g,xl]
  have vh : p^j<2^640 := by
    have h := Nat.mul_le_mul shi.le (Nat.pow_le_pow_left xhi.le 2)
    omega
  have eq : num p j=s*((x+1)^2-1) := by
    rw [num,Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
    omega
  have step : stride p∣s-2 := by
    have dv : p^2∣s-2 := (pow_dvd_pow_of_dvd (dvd_pow_self p ep.ne') 2).trans
      ((pow_dvd_pow_of_dvd (by
        have := (hp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp
          (show p^e∣x+1 from ⟨q^m,shape⟩)
        exact (Nat.pow_dvd_pow p this).trans (Benelux.highPart_full hp sel)) 2).trans sqdiv)
    rw [stride]
    split
    · subst p
      have xdiv : 4∣(x+1)^2 := pow_dvd_pow_of_dvd
        ((dvd_pow_self _ ep.ne').trans (show 2^e∣x+1 from ⟨q^m,shape⟩)) 2
      have rhs : 8∣s*(x+1)^2 := Nat.mul_dvd_mul (by omega : 2∣s) xdiv
      have jj : 2≤j := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        ((by decide : (2:ℕ)^2≤2^400).trans vl)
      have lh : 4∣2^j := Nat.pow_dvd_pow 2 jj
      omega
    exact dv
  exact clear_sound hp vl vh lo shi xl eq step check

#print axioms reduce
end RepeatedCofactor
end ErdosWoods.Three
