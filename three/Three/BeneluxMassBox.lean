import Three.BeneluxSeventhFull
import Three.BeneluxRegularDoubleJumps

/-!
# The finite box under a relative height bound

The degree-fifteen lower bound raises the center to at least
the power 71/15. Combined with the upper bound in the hypothesis,
it gives X < 2^26. The same certificate that yields the lower
bound also limits the odd auxiliary parameter to A < 481.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 500

namespace ErdosWoods.Three.Benelux.Dividing.Nine.Screen
open Shared Seventh

theorem height_box {X Y : ℕ} (low : X^71<Y^15)
    (high : Y^5 < 2^147*X^18) : X<2^26 ∧ Y<2^123 := by
  have q := Nat.pow_lt_pow_left high (by decide : 3≠0)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at q
  have u : X^71<2^441*X^54 := low.trans q
  have top : X<2^26 := by
    by_contra! h
    have b : (2:ℕ)^441≤X^17 :=
      le_trans (by decide : (2:ℕ)^441≤(2^26)^17) (Nat.pow_le_pow_left h 17)
    have := Nat.mul_le_mul_right (X^54) b
    rw [←pow_add] at this
    exact u.not_ge this
  refine ⟨top,?_⟩
  by_contra! h
  have b := Nat.pow_le_pow_left h 5
  exact (Nat.mul_le_mul_left (2^147) (Nat.pow_le_pow_left top.le 18)).not_gt
    (lt_of_le_of_lt (by decide : (2:ℕ)^147*(2^26)^18≤(2^123)^5) (b.trans_lt high))

theorem auxiliary_box {X A : ℤ} (xp : 0<X) (hi : X<2^26)
    (a : 129≤A) (power : (A+8)^15<2^30*X^4) : 2^19<X ∧ A<481 := by
  constructor
  · by_contra! h
    linarith only [power,pow_le_pow_left₀ (by decide : (0:ℤ)≤137)
      (by omega : 137≤A+8) 15,pow_le_pow_left₀ xp.le h 4]
  by_contra! h
  linarith only [power,pow_le_pow_left₀ (by decide : (0:ℤ)≤489)
    (by omega : 489≤A+8) 15,pow_le_pow_left₀ xp.le hi.le 4]

theorem odd_bound {x y s U V W B t : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (hU : y=x*U) (mid : y+1=(x+1)*V) (hW : y+2=(x+2)*W)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 1000≤x+1) (lo : 74≤s) (prod : V*B=(x+1)^8)
    (v : 2*V=2+s*((x+1)^2-1)) (tl : 74≤t) (w : 2*B=2+t*((x+1)^2-1))
    (par : s%2=1) (top : x+1<2^26) :
    2^19≤x ∧ ∃ n : ℕ, 0<n ∧ n≤57 ∧ (U*W).gcd (x*(x+2)) ∣ 8*n := by
  have vp : 0<V := by omega
  have bp : 0<B := by omega
  have xp : 1<(x+1)^2 := by nlinarith
  have pr : (V:ℤ)*B=(((x:ℤ)+1)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  zify [xp.le] at v w
  obtain ⟨A,_,k⟩ := first (by omega) v pr
  have e : (2*((x:ℤ)+1)^2+2-s)^2=A*V := by rw [←v] at k;linarith only [k]
  have a := odd_lower hx lt same ⟨U,hU⟩ mid ⟨W,hW⟩ gap par e
  obtain ⟨res,dv,_⟩ := divisor_data hx lt same hU mid hW gap par e
  obtain ⟨_,_,u,ul,parity,sm,law⟩ := odd_orientation (by omega : 1000≤(x:ℤ)+1)
    (by omega) (by omega) (by omega) (by omega) (by omega) pr v w (by omega : 0≤A) e
  obtain ⟨f,g,fp,gp,og,cross,gu,rel,ht⟩ := tight_steps (by omega) ul a res parity sm law
  have power := tight_height safe a res fp gp og cross gu rel ht
  obtain ⟨big,small⟩ := auxiliary_box (by omega) (by omega) a power
  obtain ⟨n,np,ns,eq⟩ : ∃ n:ℕ, 0<n ∧ n≤57 ∧ A-25=8*(n:ℤ) :=
    ⟨(A-25).toNat/8,by omega,by omega,by omega⟩
  refine ⟨by omega,n,np,ns,?_⟩
  rw [eq] at dv
  exact_mod_cast dv

#print axioms odd_bound
end ErdosWoods.Three.Benelux.Dividing.Nine.Screen
