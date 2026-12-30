import Three.BeneluxSeventhTight
import Three.BeneluxLastEndpoints
import Three.BeneluxRegularWindow

/-! # Degree-fifteen center inequalities from positivity of the eighth remainder -/

set_option autoImplicit false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 2400000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Shared

private theorem odd_sum (safe : Safe) {X V W s t A : ℤ} (high : 1000≤X) (vp : 0<V) (wp : 0<W)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*W=(X^2)^4)
    (v : 2*V=2+s*(X^2-1)) (w : 2*W=2+t*(X^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*X^2+2-s)^2=A*V) :
    (V+W)^15<X^64 := by
  obtain ⟨_,_,u,ul,parity,sm,law⟩ :=
    odd_orientation high vp wp lo tl par prod v w (by omega) e
  obtain ⟨f,g,fp,gp,og,cross,gu,rel,ht⟩ := tight_steps high ul ap res parity sm law
  have xp : 1<X^2 := by nlinarith only [high]
  have pos : 0<A := by omega
  have sum := (pair_criterion xp vp prod v).mp e
  have lim := tight_height safe ap res fp gp og cross gu rel ht
  have cmp : 4*(V+W)≤(A+8)*X^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤X^2-1) (by omega : X^2-1≤X^2) 2
    linarith only [sum,mul_le_mul_of_nonneg_left u pos.le]
  have x : 0<X := by omega
  linarith only [pow_le_pow_left₀ (by positivity) cmp 15,
    mul_lt_mul_of_pos_right lim (show 0<X^60 by positivity)]

theorem odd_quotient_tight (safe : Safe) {x y s V B t : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 1000≤x+1) (lo : 74≤s) (prod : V*B=(x+1)^8)
    (v : 2*V=2+s*((x+1)^2-1)) (tl : 74≤t) (w : 2*B=2+t*((x+1)^2-1))
    (par : s%2=1) : (V+B)^15<(x+1)^64 := by
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,_,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same l mid r gap par e
  obtain ⟨U,hU⟩ := l
  obtain ⟨W,hW⟩ := r
  have res := (divisor_data hx lt same hU mid hW gap par e).1
  exact_mod_cast odd_sum safe (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) pr v w a res e

theorem odd_quotient (safe : Safe) {x y s V B t : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 1000≤x+1) (lo : 74≤s) (prod : V*B=(x+1)^8)
    (v : 2*V=2+s*((x+1)^2-1)) (tl : 74≤t) (w : 2*B=2+t*((x+1)^2-1))
    (par : s%2=1) : (V+B)^15<2*(x+1)^64 := by
  have h := odd_quotient_tight safe hx lt same l mid r gap high lo prod v tl w par
  omega

#print axioms odd_quotient
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh

namespace ErdosWoods.Three.Benelux.Dividing

private theorem from_sum15 {X V B s : ℕ} (xp : 0<X) (sp : 74≤s) (prod : V*B=X^8)
    (v : 2*V=2+s*(X^2-1)) (sum : (V+B)^15<X^64) :
    32768*X^26<s^15 ∧ X^71<(X*V)^15 ∧ (X*V)^15<X^79 := by
  have a := (Nat.pow_le_pow_left (Nat.le_add_left B V) 15).trans_lt sum
  have b := (Nat.pow_le_pow_left (Nat.le_add_right V B) 15).trans_lt sum
  have vp : 0<V := by omega
  have low : X^56<V^15 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^64))
    linarith only [Nat.mul_lt_mul_of_pos_right a (show 0<V^15 by positivity),
      congrArg (fun u : ℕ => u^15) prod]
  have z : 2*V≤s*X^2 := by
    have u := congrArg (fun k : ℕ => s*k) (Nat.sub_add_cancel (show 1≤X^2 from Nat.pow_pos xp))
    linarith only [v,sp,u]
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^30))
    linarith only [Nat.pow_le_pow_left z 15,low]
  · linarith only [Nat.mul_lt_mul_of_pos_left low (show 0<X^15 by positivity)]
  linarith only [Nat.mul_lt_mul_of_pos_left b (show 0<X^15 by positivity)]

theorem window15_tight_of_safe (safe : Nine.Seventh.Safe) {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    32768*(x+1)^26<s^15 ∧ (x+1)^71 < (y+1)^15 ∧ (y+1)^15 < (x+1)^79 := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  by_cases par : s%2=1
  · have sum := Nine.Seventh.odd_quotient_tight safe hx lt same l mid r gap high lo prod v tl w par
    rw [mid]
    exact from_sum15 (by omega) lo prod v sum
  obtain ⟨a,b,d⟩ := Shared.even_multiplier_window hx lt same l m r cap gap (by omega)
  have xp : 0<x+1 := by omega
  have q := Nat.pow_lt_pow_left a (by decide : 15≠0)
  have f := Nat.pow_lt_pow_left b (by decide : 15≠0)
  have g := Nat.pow_lt_pow_left d (by decide : 15≠0)
  refine ⟨?_,?_,?_⟩
  · by_contra! neg
    have h := Nat.pow_le_pow_left neg 67
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at q
    rw [mul_pow,←pow_mul,←pow_mul] at h
    exact q.not_ge (h.trans (Nat.mul_le_mul (by decide +kernel)
      (Nat.pow_le_pow_right xp (by decide))))
  · by_contra! neg
    have e : (y+1)^15≤(x+1)^71 := by omega
    have h := Nat.pow_le_pow_left e 67
    rw [←pow_mul,←pow_mul] at h f
    exact f.not_ge (h.trans (Nat.pow_le_pow_right xp (by decide)))
  by_contra! neg
  have e : (x+1)^79≤(y+1)^15 := by omega
  have h := Nat.pow_le_pow_left e 67
  rw [←pow_mul,←pow_mul] at h g
  exact g.not_ge ((Nat.pow_le_pow_right xp (by decide)).trans h)

theorem window15_of_safe (safe : Nine.Seventh.Safe) {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    16384*(x+1)^26<s^15 ∧ (x+1)^71 < 2*(y+1)^15 ∧ (y+1)^15 < 2*(x+1)^79 := by
  have h := window15_tight_of_safe safe hx lt same l m r gap cap
  omega

#print axioms window15_of_safe
end ErdosWoods.Three.Benelux.Dividing
