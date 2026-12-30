import Three.BeneluxMassEighth

/-! # The degree-sixteen asymptotic window for the center -/

set_option autoImplicit false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared Seventh

theorem odd_data {x y s V B t : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (mid : y+1=(x+1)*V) (r : x+2∣y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 1000≤x+1) (lo : 74≤s) (prod : V*B=(x+1)^8)
    (v : 2*V=2+s*((x+1)^2-1)) (tl : 74≤t) (w : 2*B=2+t*((x+1)^2-1))
    (par : s%2=1) :
    ∃ A : ℤ, 129≤A ∧ A%8=1 ∧ (A+8)^8 < 2^31*((x:ℤ)+1)^2 ∧
    4*((V:ℤ)+B)=8*((x:ℤ)+1)^4+A*(((x:ℤ)+1)^2-1)^2 := by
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
  obtain ⟨_,_,u,ul,parity,sm,law⟩ := odd_orientation (by omega : 1000≤(x:ℤ)+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) pr v w (by omega : 0≤A) e
  obtain ⟨f,g,fp,gp,og,cross,gu,rel,ht⟩ := tight_steps (by omega) ul a res parity sm law
  have h : 1<((x:ℤ)+1)^2 := by exact_mod_cast xp
  have sum := (pair_criterion h (by omega) pr v).mp e
  rw [←pow_mul,show 2*2=4 by decide] at sum
  exact ⟨A,a,res,eighth a res fp gp og cross gu rel ht,sum⟩

theorem sum8 {X V B : ℕ} {A : ℤ} (xp : 1<X)
    (ap : 129≤A) (height : (A+8)^8 < 2^31*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) :
    (V+B)^8<2^15*X^34 := by
  have a : 1<(X:ℤ)^2 := by nlinarith
  have px : 0<(X:ℤ) := by omega
  have cmp : 4*((V:ℤ)+B)≤(A+8)*(X:ℤ)^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤(X:ℤ)^2-1) (by omega : (X:ℤ)^2-1≤(X:ℤ)^2) 2
    linarith only [sum,mul_le_mul_of_nonneg_left u (by omega : 0≤A)]
  have z : ((V:ℤ)+B)^8<2^15*(X:ℤ)^34 := by
    linarith only [pow_le_pow_left₀ (by positivity) cmp 8,
      mul_lt_mul_of_pos_right height (show 0<(X:ℤ)^32 by positivity)]
  exact_mod_cast z

theorem from_sum8 {X V B s : ℕ} (xp : 0<X) (sp : 74≤s) (prod : V*B=X^8)
    (v : 2*V=2+s*(X^2-1)) (sum : (V+B)^8<2^15*X^34) :
    X^14<2^7*s^8 ∧ X^38<2^15*(X*V)^8 ∧ (X*V)^8<2^15*X^42 := by
  have a := (Nat.pow_le_pow_left (Nat.le_add_left B V) 8).trans_lt sum
  have b := (Nat.pow_le_pow_left (Nat.le_add_right V B) 8).trans_lt sum
  have vp : 0<V := by omega
  have low : X^30<2^15*V^8 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^34))
    linarith only [Nat.mul_lt_mul_of_pos_right a (show 0<V^8 by positivity),
      congrArg (fun u : ℕ => u^8) prod]
  have z : 2*V≤s*X^2 := by
    have u := congrArg (fun k : ℕ => s*k) (Nat.sub_add_cancel (show 1≤X^2 from Nat.pow_pos xp))
    linarith only [v,sp,u]
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (X^16))
    linarith only [Nat.pow_le_pow_left z 8,low]
  · linarith only [Nat.mul_lt_mul_of_pos_left low (show 0<X^8 by positivity)]
  linarith only [Nat.mul_lt_mul_of_pos_left b (show 0<X^8 by positivity)]

end ErdosWoods.Three.Benelux.Dividing.Nine.Mass

namespace ErdosWoods.Three.Benelux.Dividing
open Nine.Mass

theorem window16 {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    (x+1)^14<2^7*s^8 ∧ (x+1)^38<2^15*(y+1)^8 ∧ (y+1)^8<2^15*(x+1)^42 := by
  obtain ⟨high,lo,V,B,t,mid,_,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  by_cases par : s%2=1
  · obtain ⟨A,ap,_,power,sum⟩ := odd_data hx lt same l mid r gap high lo prod v tl w par
    have a := sum8 (X:=x+1) (V:=V) (B:=B) (by omega) ap (by push_cast;exact power) (by push_cast;exact sum)
    rw [mid]
    exact from_sum8 (by omega) lo prod v a
  obtain ⟨a,b,d⟩ := Shared.even_multiplier_window hx lt same l m r cap gap (by omega)
  have xp : 0<x+1 := by omega
  have q := Nat.pow_lt_pow_left a (by decide : 8≠0)
  have f := Nat.pow_lt_pow_left b (by decide : 8≠0)
  have g := Nat.pow_lt_pow_left d (by decide : 8≠0)
  refine ⟨?_,?_,?_⟩
  · have h : (x+1)^14<s^8 := by
      by_contra! neg
      have z := Nat.pow_le_pow_left neg 67
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at q
      rw [←pow_mul,←pow_mul] at z
      exact q.not_ge (z.trans ((Nat.pow_le_pow_right xp (by decide : 14*67≤130*8)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(67*8)))))
    omega
  · have h : (x+1)^38<(y+1)^8 := by
      by_contra! neg
      have z := Nat.pow_le_pow_left neg 67
      rw [←pow_mul,←pow_mul] at f z
      exact f.not_ge (z.trans (Nat.pow_le_pow_right xp (by decide)))
    omega
  have h : (y+1)^8<(x+1)^42 := by
    by_contra! neg
    have z := Nat.pow_le_pow_left neg 67
    rw [←pow_mul,←pow_mul] at g z
    exact g.not_ge ((Nat.pow_le_pow_right xp (by decide)).trans z)
  omega

#print axioms window16
end ErdosWoods.Three.Benelux.Dividing
