import Three.BeneluxTenthWindow
import Three.BeneluxEvenRank

/-!
# Matching the spectral upper bound to the tenth and eleventh powers

If V ∣ X¹⁰ then V ∣ (s−2)⁵. The quotient T satisfies
s ∣ 2T+64, so V is less than 17s⁴/8. The resulting lower bound
2X¹¹ < 69Y³ has exponent 11/3, above the comparison exponent 241/67.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 7000
namespace ErdosWoods.Three.Benelux.Dividing

private theorem quotient_lower {X V s : ℕ} (high : 1000≤X) (lo : 1155≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^10) : 8*V<17*s^4 := by
  let t := s-2
  have te : t+2=s := by unfold t;omega
  have form : 2*V+t=s*X^2 := by
    linarith only [v,te,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith))]
  have dt : V.gcd (X^2) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left V (X^2)) 2)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have d : V∣t^5 := (gcd_power (by decide : 0<5) (b:=X^2) (by rw [←pow_mul];exact dvd)).trans
    (pow_dvd_pow_of_dvd dt 5)
  obtain ⟨T,h⟩ := d
  have rem : (s:ℤ) ∣ 2*(T:ℤ)+64 := by
    refine ⟨2*((t:ℤ)^4-2*t^3+4*t^2-8*t+16)-((X:ℤ)^2-1)*T,?_⟩
    zify at form te h
    linear_combination ((t:ℤ)^4-2*t^3+4*t^2-8*t+16)*2*te - (T:ℤ)*form
        + (T:ℤ)*te - 2*h
  have bound : s ≤ 2*T+64 :=
    Nat.le_of_dvd (by omega) (by exact_mod_cast rem)
  have vp : 0 < V := by omega
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
  have lt : t^5<s^5 := Nat.pow_lt_pow_left (by omega) (by decide)
  linarith only [h,lt,Nat.mul_le_mul_right V bound,Nat.mul_le_mul_right V lo]

private theorem compare_11 {X V s : ℕ} (high : 1000≤X) (lo : 1155≤s)
    (v : 2*V=2+s*(X^2-1)) (dvd : V∣X^10) : 2*X^8<69*V^3 := by
  have vp : 0<V := by omega
  have cmp : 1000*s*X^2<2001*V := by
    have a := Nat.mul_le_mul_left s (show 2001≤X^2 by nlinarith)
    linarith only [a,v,congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel
      (show 1≤X^2 by nlinarith))]
  have h := quotient_lower high lo v dvd
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4*1000^4*V))
  calc
    _ = 1000^4*X^8*(8*V) := by ring
    _ < 1000^4*X^8*(17*s^4) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = 17*(1000*s*X^2)^4 := by ring
    _ < 17*(2001*V)^4 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left cmp (by decide)) (by decide)
    _ = (17*2001^4)*V^4 := by ring
    _ ≤ (4*1000^4*69)*V^4 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

open Shared

theorem center_lower_11 {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^11) :
    2*(x+1)^11<69*(y+1)^3 := by
  have l : x∣y := div 0 (by decide)
  have m := div 1 (by decide)
  have r := div 2 (by decide)
  have hx : 0<x := by
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have high := dividing_start hx lt same l m r
  obtain ⟨s,lo,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨V,v⟩ := m
  have eq : 2*V=2+s*((x+1)^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [show (x+1)^2-1=x*(x+2) by apply Nat.sub_eq_of_eq_add;ring]
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  have dvd : V∣(x+1)^10 := by
    rw [v,pow_succ' (x+1) 10] at cap
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) cap
  rw [v]
  linarith only [Nat.mul_lt_mul_of_pos_left (compare_11 (by omega) lo eq dvd)
    (show 0<(x+1)^3 by positivity)]

#print axioms center_lower_11
end ErdosWoods.Three.Benelux.Dividing
