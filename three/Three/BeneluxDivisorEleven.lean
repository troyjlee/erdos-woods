import Three.BeneluxDivisorBound

/-! # The two eleventh-power endpoints cannot coexist with a ninth-power center -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace ErdosWoods.Three.Benelux.Dividing.Nine
open Shared

private theorem incompatible_eleven {X V A : ℤ} (high : 1000≤X)
    (ap : 129≤A) (upper : 32*V≤(A-25)^5)
    (low : 4*X^4≤(A+8)*V) (sep : 200≤A → A^7<16384*X^4) : False := by
  have f : 128*X^4 ≤ (A+8)*(A-25)^5 := by
    linarith only [low,mul_le_mul_of_nonneg_left upper (show 0≤A+8 by omega)]
  have big : 200≤A := by
    by_contra! h
    have b := pow_le_pow_left₀ (by omega : 0≤A-25) (by omega : A-25≤175) 5
    have u := mul_le_mul (show A+8≤208 by omega) b (pow_nonneg (by omega) _) (by decide)
    linarith only [f,u,pow_le_pow_left₀ (by decide : (0:ℤ)≤1000) high 4]
  have k : 128*(A+8)≤A^2 := by nlinarith only [big]
  have u := mul_le_mul k (pow_le_pow_left₀ (by omega : 0≤A-25) (by omega : A-25≤A) 5)
    (pow_nonneg (by omega) _) (sq_nonneg _)
  linarith only [u,f,sep big]

private theorem endpoint_power {a b u : ℕ} (ha : 0<a) (h : b=a*u) (d : b∣a^11) :
    u ≤ (u.gcd a)^10 := by
  rw [h,pow_succ' a 10] at d
  have g := gcd_power (by decide : 0<10) (Nat.dvd_of_mul_dvd_mul_left ha d)
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ ha)) g

theorem odd_eleven {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (par : s%2=1) (cap : y+1∣(x+1)^9) :
    ¬(y∣x^11 ∧ y+2∣(x+2)^11) := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ :=
    center_factors hx lt same l m r gap cap
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,ap,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  have est := odd_estimates (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) pr v w ap e
  obtain ⟨U,hU⟩ := l
  obtain ⟨W,hW⟩ := r
  let G := U.gcd x * W.gcd (x+2)
  have d : (↑(2*G:ℕ):ℤ)∣A-25 := by
    unfold G
    push_cast
    rw [←mul_assoc]
    exact separate_divisor hx lt same hU mid hW gap par e
  have q : (↑(2*G:ℕ):ℤ)≤A-25 := by
    have c := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp d)
    omega
  rintro ⟨left,right⟩
  have g : V^2 ≤ U*W := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<x*(x+2) by positivity)
    have p := congrArg₂ (fun a b : ℕ => a*b) hU hW
    have z : (y+1)^2=V^2*(x+1)^2 := by rw [mid];ring
    linarith only [p,z,Nat.pow_le_pow_left vp 2]
  have u : V≤G^5 := by
    have h : V^2 ≤ G^10 := by
      unfold G
      rw [mul_pow]
      exact g.trans (Nat.mul_le_mul (endpoint_power hx hU left) (endpoint_power (by omega) hW right))
    by_contra! bad
    have v1 := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [←pow_mul,show 5*2=10 by decide] at v1
    omega
  apply incompatible_eleven (by omega) a _ est.1 est.2
  have h := pow_le_pow_left₀ (by positivity) q 5
  push_cast at h
  linarith only [h,show (V:ℤ)≤(G:ℤ)^5 by exact_mod_cast u]

end ErdosWoods.Three.Benelux.Dividing.Nine

namespace ErdosWoods.Three.Benelux.Shared

theorem ninth_not_elevenths {x y : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2)
    (cap : y+1∣(x+1)^9) : ¬ (y∣x^11 ∧ y+2∣(x+2)^11) := by
  have high := dividing_start hx lt same l m r
  obtain ⟨s,_,gap⟩ := dividing_gap_1155 (by omega) lt same l m r
  rcases Nat.even_or_odd s with even|odd
  · rintro ⟨u,w⟩
    apply (ninth_endpoints hx lt same l m r gap even cap).2.2
    exact ⟨u.trans (pow_dvd_pow _ (by decide)),w.trans (pow_dvd_pow _ (by decide))⟩
  exact Dividing.Nine.odd_eleven hx lt same l m r gap (Nat.odd_iff.mp odd) cap

#print axioms ninth_not_elevenths
end ErdosWoods.Three.Benelux.Shared
