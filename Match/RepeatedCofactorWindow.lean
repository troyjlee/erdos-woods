import Match.RepeatedCofactorSmall
import Match.RepeatedCofactorBound

/-! # The remaining square-cofactor window -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace ErdosWoods.Three
open Real

variable {x y p e q m s : ℕ}

/-- The size of the tenfold-jump prime power is bounded independently
of the centre when its cofactor is a square. -/
theorem selected_square_small (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^55≤x+1)
    (hp : p.Prime) (shape : x+1=p^e*q^2)
    (sel : 10*(x+1).factorization p ≤ (y+1).factorization p)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) : p^e < 2^11 ∧ s < 2^23 := by
  have keep (r : ℕ) (pr : r.Prime) (dv : r∣x+1)
      (h : (p^e).factorization r≠0) : 4≤(y+1).factorization r := by
    have u := Nat.dvd_of_factorization_pos h
    have eq := (Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow u)
    subst r
    have := hp.factorization_pos_of_dvd (by omega : x+1≠0) dv
    omega
  have lift (r : ℕ) (pr : r.Prime) (dv : r∣x+1)
      (one : (x+1).factorization r=1) : 4≤(y+1).factorization r := by
    apply keep r pr dv
    rw [shape] at dv
    rcases pr.dvd_mul.mp dv with a|a
    · exact (pr.factorization_pos_of_dvd (pow_ne_zero e hp.ne_zero) a).ne'
    have sqd : r^2∣x+1 := by
      rw [shape]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow a) 2) _
    have := (pr.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp sqd
    omega
  have pp : 0<p^e := Nat.pow_pos hp.pos
  have cost := RepeatedCofactor.local_cost pp ⟨q^2,shape⟩ lt same div gap (by omega) keep lift
  obtain ⟨t,lo,gt,sqdiv,_⟩ := high_data lt same div
  have hx : 0<x := by omega
  have eq := Nat.eq_of_mul_eq_mul_left
    (show 0<x*(x+1)*(x+2) by positivity) (gt.symm.trans gap)
  subst t
  have ps := (Nat.pow_le_pow_left (PowerSpacing.selected_part hp shape sel) 2).trans
    ((Nat.le_of_dvd (by omega : 0<s-2) sqdiv).trans (Nat.sub_le _ _))
  have highLog := log_le_log (by positivity : (0:ℝ)<2^55)
    (show (2:ℝ)^55 ≤(x:ℝ)+1 by exact_mod_cast high)
  rw [log_pow,Nat.cast_ofNat] at highLog
  constructor
  · by_contra! h
    have a := log_le_log (by positivity : (0:ℝ)<2^11)
      (show (2:ℝ)^11 ≤(↑(p^e:ℕ):ℝ) by exact_mod_cast h)
    have b := log_le_log (by positivity : (0:ℝ)<(↑(p^e:ℕ):ℝ)^2)
      (show (↑(p^e:ℕ):ℝ)^2≤s by exact_mod_cast ps)
    rw [log_pow,Nat.cast_ofNat] at a b
    linarith only [cost,highLog,a,b,log_two_gt_d9]
  by_contra! h
  have a := log_le_log (by positivity : (0:ℝ)<2^23)
    (show (2:ℝ)^23 ≤s by exact_mod_cast h)
  rw [log_pow,Nat.cast_ofNat] at a
  linarith only [cost,highLog,a,log_two_gt_d9,
    log_nonneg (by exact_mod_cast pp : (1:ℝ)≤(↑(p^e:ℕ):ℝ))]

/-- A two-prime centre with repeated larger cofactor is in a finite
window. Its larger prime strictly exceeds the gap multiplier. -/
theorem match_two_repeated (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^58≤x+1)
    (hp : p.Prime) (hq : q.Prime) (ep : 0<e) (shape : x+1=p^e*q^m)
    (orient : p^e≤q^m) (bad : m≠1)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) :
    m=2 ∧ x+1<2^200 ∧ p^e<2^11 ∧ s<2^23 ∧ 2^23<q := by
  have sel := PowerSpacing.forced lt same div high hp hq shape orient
  have ceiling : x+1<2^200 := by
    by_contra! h
    exact bad (selected_cofactor_one_200 lt same div h hp hq ep shape sel)
  have pos : m≠0 := by
    intro eq
    rw [eq,pow_zero] at shape orient
    omega
  have up := selected_cofactor_le_two lt same div (by omega) hp shape sel
  have eq : m=2 := by omega
  subst m
  obtain ⟨small,short⟩ := selected_square_small lt same div (by omega) hp shape sel gap
  refine ⟨rfl,ceiling,small,short,?_⟩
  by_contra! h
  have := Nat.mul_le_mul small.le (Nat.pow_le_pow_left h 2)
  omega

#print axioms selected_square_small
#print axioms match_two_repeated
end ErdosWoods.Three
