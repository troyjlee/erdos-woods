import Three.BeneluxMassEven

/-!
# Center denominators and the common part

Set X=x+1, Y=y+1. If X divides Y and Y divides X⁹, write V=Y/X and
B=X⁹/Y. The reduced numerators Y⁷/gcd(Y⁷,X⁶¹) and X⁹/gcd(X⁹,Y⁷) measure
the two disjoint excesses in the prime exponents. Both have eighth
power greater than X/2¹⁷⁵. The common part gcd(V,B) has fifteenth power
below 2³⁰ X⁴.
-/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared

theorem factors {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    ∃ V B : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*B ∧
    (V.gcd B)^15<2^30*(x+1)^4 ∧
    ∀ H : ℕ, 0<H → (V∣H^4*B^27 ∨ B∣H^4*V^27) → x+1<2^175*H^8 := by
  have start := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  obtain ⟨high,lo,V,B,t,mid,c,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  refine ⟨V,B,mid,c,?_⟩
  rcases Nat.even_or_odd s with ev|od
  · have g := even_gcd hx lt same l mid r gap ev c prod
    apply even_cost high prod _ _ g
    · have := Nat.mul_le_mul_right ((x+1)^2-1) lo
      omega
    have := Nat.mul_le_mul_right ((x+1)^2-1) tl
    omega
  have par := Nat.odd_iff.mp od
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,_,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  obtain ⟨U,l⟩ := l
  obtain ⟨W,r⟩ := r
  obtain ⟨res,_,_⟩ := divisor_data hx lt same l mid r gap par e
  refine odd_cost (s:=(s:ℤ)) (t:=(t:ℤ)) high (by omega) (by omega) (by omega)
    prod ?_ ?_ a res ?_ <;> push_cast
  · exact v
  · exact w
  · exact e

theorem fourth_hi {X Y V B H : ℕ} (xp : 0<X) (yp : 0<Y)
    (u : Y=X*V) (v : X^9=Y*B) (d : Y^7∣H*X^61) : V∣H^4*B^27 := by
  apply (Nat.mul_dvd_mul_iff_left (show 0<Y^27*X by positivity)).mp
  have a : Y^27*X*V=(Y^7)^4 := by rw [mul_assoc,←u];ring
  have b : Y^27*X*(H^4*B^27)=(H*X^61)^4 := by
    calc
      _ = H^4*X*(Y*B)^27 := by ring
      _ = _ := by rw [←v];ring
  rw [a,b]
  exact pow_dvd_pow_of_dvd d 4

theorem fourth_lo {X Y V B H : ℕ} (xp : 0<X) (yp : 0<Y)
    (u : Y=X*V) (v : X^9=Y*B) (d : X^9∣H*Y^7) : B∣H^4*V^27 := by
  apply (Nat.mul_dvd_mul_iff_left (show 0<X^27*Y by positivity)).mp
  have a : X^27*Y*B=(X^9)^4 := by rw [mul_assoc,←v];ring
  have b : X^27*Y*(H^4*V^27)=(H*Y^7)^4 := by
    calc
      _ = H^4*Y*(X*V)^27 := by ring
      _ = _ := by rw [←u];ring
  rw [a,b]
  exact pow_dvd_pow_of_dvd d 4

theorem numerator {a b : ℕ} (ap : 0<a) :
    0<a/a.gcd b ∧ a∣a/a.gcd b*b := by
  have h := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  refine ⟨Nat.pos_of_mul_pos_right (h.symm ▸ ap),?_⟩
  exact dvd_trans (dvd_of_eq h.symm) (mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _))

end ErdosWoods.Three.Benelux.Dividing.Nine.Mass

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine.Mass

theorem center_mass {x y H : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (hp : 0<H) (d : (y+1)^7∣H*(x+1)^61 ∨ (x+1)^9∣H*(y+1)^7) :
    x+1<2^175*H^8 := by
  obtain ⟨V,B,u,v,_,cost⟩ := factors hx lt same l m r cap
  apply cost H hp
  exact d.imp (fourth_hi (by omega) (by omega) u v) (fourth_lo (by omega) (by omega) u v)

theorem center_denominators {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9) :
    x+1<2^175*((y+1)^7/((y+1)^7).gcd ((x+1)^61))^8 ∧
    x+1<2^175*((x+1)^9/((x+1)^9).gcd ((y+1)^7))^8 := by
  have a := numerator (b:=(x+1)^61) (show 0<(y+1)^7 by positivity)
  have b := numerator (b:=(y+1)^7) (show 0<(x+1)^9 by positivity)
  exact ⟨center_mass hx lt same l m r cap a.1 (.inl a.2),
    center_mass hx lt same l m r cap b.1 (.inr b.2)⟩

theorem center_common {x y V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2) (endp : (x+1)^9=(y+1)*B) :
    (V.gcd B)^15<2^30*(x+1)^4 := by
  obtain ⟨V',B',u,v,g,_⟩ := factors hx lt same l ⟨V,mid⟩ r ⟨B,endp⟩
  rwa [Nat.eq_of_mul_eq_mul_left (by positivity) (u.symm.trans mid),
    Nat.eq_of_mul_eq_mul_left (by positivity) (v.symm.trans endp)] at g

#print axioms center_mass
#print axioms center_denominators
#print axioms center_common
end ErdosWoods.Three.Benelux.Shared
