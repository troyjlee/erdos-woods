import Match.ConcentrationPowers

/-! # Excluding centers with a prime power next to a power of the base -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1200
noncomputable section
namespace ErdosWoods.Three
open Benelux Real Comparison.Orders
open private selected_size from Match.ConcentrationPowers

theorem match_concentration_factor {x y p a k L : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (ap : 0<a)
    (center : x+1=p^a*L) (neighbor : L=p^k+1 ∨ L+1=p^k)
    (big : 2^454≤x+1) :
    ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣L ∧ 10*(x+1).factorization q < (y+1).factorization q ∧
      (q^((x+1).factorization q))^5 < 2^59*(x+1) ∧ (q=2 → 8∣x+1) := by
  let E := tenExcess (x+1) (y+1)
  have ne : E/p^(E.factorization p)≠1 := by
    have c := match_concentration_powers lt same div pr ap center neighbor
    change x+1<2^454*(E/p^(E.factorization p))^5 at c
    intro h
    rw [h,one_pow,mul_one] at c
    exact c.not_ge big
  obtain ⟨q,hq,neq,dx,sel⟩ := SinglePrime.other same pr ne
  have dl : q∣L := by
    rw [center] at dx
    exact (hq.dvd_mul.mp dx).resolve_left fun d =>
      neq ((Nat.prime_dvd_prime_iff_eq hq pr).mp (hq.dvd_of_dvd_pow d))
  have xp : 0<x+1 := by omega
  have d := (hq.pow_dvd_iff_le_factorization xp.ne').mpr (le_refl ((x+1).factorization q))
  refine ⟨q,hq,neq,dl,sel,selected_size lt same div hq d sel.le,?_⟩
  intro two
  subst q
  have large := highPart_gt_one (Y:=y+1) xp ⟨2,hq,dx,sel.le⟩
  have even := (highPart_prime_iff (Y:=y+1) xp hq).mpr ⟨dx,sel.le⟩
  have parity := highPart_parity (by omega : 0<x) (by omega : 0<y) same (div 1 (by decide)) large
  exact (parity.2 even).trans (highPart_dvd _ _)

/-- This conclusion rules out every larger partner in the stated family. -/
theorem match_concentration_prime_power {x y p a k q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (ap : 0<a) (qr : q.Prime)
    (center : x+1=p^a*q^m) (neighbor : q^m=p^k+1 ∨ q^m+1=p^k)
    (balance : p^a≤(q^m)^3) : x+1<2^454 := by
  by_contra! big
  obtain ⟨t,ht,_,dl,sel,_,_⟩ := match_concentration_factor lt same div pr ap center neighbor big
  have eq := (Nat.prime_dvd_prime_iff_eq ht qr).mp (ht.dvd_of_dvd_pow dl)
  subst t
  have d : q^m∣x+1 := by rw [center];exact dvd_mul_left _ _
  have small := selected_size lt same div qr d sel.le
  have u : x+1≤(q^m)^4 := by
    rw [center,show (q^m)^4=(q^m)^3*q^m by ring]
    exact Nat.mul_le_mul_right _ balance
  let L := q^m
  let X := x+1
  have xp : 0<X := by unfold X;omega
  have lp : 0<L := Nat.pow_pos qr.pos
  have b := log_le_log (by positivity : (0:ℝ)<2^454)
    (show (2:ℝ)^454≤X by exact_mod_cast (show 2^454≤X from big))
  have c := log_lt_log (by positivity : (0:ℝ)<(L:ℝ)^5)
    (show (L:ℝ)^5<2^59*X by exact_mod_cast (show L^5<2^59*X from small))
  have r := log_le_log (by positivity : (0:ℝ)<X)
    (show (X:ℝ)≤(L:ℝ)^4 by exact_mod_cast (show X≤L^4 from u))
  rw [log_pow] at b r
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at c
  norm_num only [Nat.cast_ofNat] at b r c
  linarith only [b,c,r,log_two_gt_d9]

/-- A form with only linear conditions on the two exponents of p. -/
theorem match_concentration_exponents {x y p a k q m : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (pr : p.Prime) (ap : 0<a) (qr : q.Prime)
    (center : x+1=p^a*q^m) (neighbor : q^m=p^k+1 ∨ q^m+1=p^k)
    (balance : a+3≤3*k) : a+k≤454 := by
  have b := pr.two_le
  have u : p^(k-1)≤q^m := by
    have step : p^(k-1)*2≤p^k := by
      calc
        _ ≤ p^(k-1)*p := Nat.mul_le_mul_left _ b
        _ = _ := by rw [←pow_succ,show k-1+1=k by omega]
    omega
  have small : p^a≤(q^m)^3 := by
    calc
      _ ≤ p^((k-1)*3) := Nat.pow_le_pow_right pr.pos (by omega)
      _ ≤ (q^m)^3 := by rw [pow_mul];exact Nat.pow_le_pow_left u 3
  have h := match_concentration_prime_power lt same div pr ap qr center neighbor small
  by_contra! high
  apply h.not_ge
  calc
    2^454 ≤ p^454 := Nat.pow_le_pow_left b _
    _ ≤ p^(a+(k-1)) := Nat.pow_le_pow_right pr.pos (by omega)
    _ ≤ x+1 := by rw [pow_add,center];exact Nat.mul_le_mul_left _ u

#print axioms match_concentration_exponents
#print axioms match_concentration_factor
#print axioms match_concentration_prime_power
end ErdosWoods.Three
