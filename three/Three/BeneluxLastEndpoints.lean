import Three.BeneluxDivisorThirteen
import Three.BeneluxLastClash

/-!
# The odd endpoint quotients when the center divides the ninth power

The common gcd controls the product, and a second estimate uses the
product of the two individual gcds. These give different exponents.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem compare_gcds {A : ℤ} {g G V : ℕ} (ap : 129≤A)
    (d : (g:ℤ)∣A-25) (f : 2*(G:ℤ)∣A-25)
    (u : (A-25)^15<(V:ℤ)^2) (v : (A-25)^17<2^17*(V:ℤ)^2) :
    g^15<V^2 ∧ G^17<V^2 ∧ 2*G^8<V := by
  have lb : (g:ℤ)≤A-25 := by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp d)
    omega
  have sep : 2*(G:ℤ)≤A-25 := by
    have r : (↑(2*G:ℕ):ℤ)∣A-25 := by push_cast;exact f
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp r)
    omega
  have one := (pow_le_pow_left₀ (by positivity) lb 15).trans_lt u
  have two : (G:ℤ)^17<(V:ℤ)^2 := by
    have z := (pow_le_pow_left₀ (by positivity) sep 17).trans_lt v
    rw [mul_pow] at z
    exact lt_of_mul_lt_mul_left z (by decide)
  refine ⟨by exact_mod_cast one,by exact_mod_cast two,?_⟩
  by_contra! bad
  have z := Nat.pow_le_pow_left bad 2
  have k := mul_le_mul (by omega : 8≤A-25) (pow_le_pow_left₀ (by positivity) sep 16)
    (by positivity) (by omega)
  linarith only [k,v,show (V:ℤ)^2≤(2*(G:ℤ)^8)^2 by exact_mod_cast z]

theorem odd_gcds {x y s U W : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : y=x*U) (m : x+1∣y+1) (r : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    let G := U.gcd x * W.gcd (x+2)
    ((U*W).gcd (x*(x+2)))^15<U*W ∧ G^17<U*W ∧ G^8<U ∧ G^8<W := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ :=
    center_factors hx lt same ⟨U,l⟩ m ⟨W,r⟩ gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,ap,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same ⟨U,l⟩ mid ⟨W,r⟩ gap par e
  obtain ⟨res,d,_⟩ := divisor_data hx lt same l mid r gap par e
  have f := separate_divisor hx lt same l mid r gap par e
  rw [mul_assoc,←Nat.cast_mul] at f
  obtain ⟨_,u,z⟩ := odd_heights (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) pr v w a res e
  obtain ⟨joint,both,one⟩ := compare_gcds a d f u z
  have h : V^2 ≤ U*W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<x*(x+2) by positivity)
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    have h : (y+1)^2=V^2*(x+1)^2 := by rw [mid];ring
    linarith only [p,h,Nat.pow_le_pow_left vp 2]
  have vl : V≤U := by
    apply Nat.le_of_mul_le_mul_left _ hx
    linarith only [l,mid,vp]
  have vr : V≤2*W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<x+2 by omega)
    linarith only [r,mid,Nat.zero_le (x*V)]
  exact ⟨joint.trans_le h,both.trans_le h,by omega,by omega⟩

private theorem endpoint_power_bound {a b u k : ℕ} (ha : 0<a) (hk : 0<k)
    (h : b=a*u) (d : b∣a^(k+1)) : u ≤ (u.gcd a)^k := by
  rw [h,pow_succ' a k] at d
  have g := gcd_power hk (Nat.dvd_of_mul_dvd_mul_left ha d)
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ ha)) g

theorem odd_endpoints {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    (¬ y∣x^9) ∧ (¬ y+2∣(x+2)^9) ∧ ¬(y∣x^18 ∧ y+2∣(x+2)^18) := by
  obtain ⟨U,u⟩ := l
  obtain ⟨W,w⟩ := r
  obtain ⟨_,both,left,right⟩ := odd_gcds hx lt same u m w gap par cap
  have rp : 0<x+2 := by omega
  refine ⟨fun h => left.not_ge ?_,fun h => right.not_ge ?_,?_⟩
  · exact (endpoint_power_bound hx (by decide : 0<8) u h).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right W rp)) _)
  · exact (endpoint_power_bound rp (by decide : 0<8) w h).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.gcd_pos_of_pos_right U hx)) _)
  rintro ⟨l,r⟩
  rw [mul_pow] at both
  exact both.not_ge (Nat.mul_le_mul (endpoint_power_bound hx (by decide : 0<17) u l)
    (endpoint_power_bound rp (by decide : 0<17) w r))

#print axioms odd_gcds
#print axioms odd_endpoints
end ErdosWoods.Three.Benelux.Dividing.Nine
