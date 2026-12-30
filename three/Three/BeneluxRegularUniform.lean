import Three.BeneluxRegularLastHeight

/-! # Uniform endpoint jumps for an even gap multiplier

The possible low-height alternative in `even_multiplier_cases` has center
divisible by sixty. The first-seed height estimate rules out that height
on regular orbits. The trace estimate applies without any restriction
modulo sixty. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem even_multiplier_jumps {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (os : s%2=0) :
    2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118) := by
  rcases even_multiplier_cases hx lt same l m r cap gap os with ⟨q,_⟩|h
  case inr => exact h
  have even : 2∣x+1 := by omega
  obtain ⟨_,_,V,B,_,mid,c,prod,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  obtain ⟨u,eh⟩ := Nat.even_iff.mpr os
  have g : y-x=x*(x+1)*(x+2)*u := by rw [eh] at gap;linarith only [gap]
  rcases even_factors hx lt same l mid r gap ⟨u,eh⟩ c with
    ⟨R,S,rp,rs,xs,co,v,_⟩|⟨R,S,rp,rs,xs,co,_,v⟩|⟨dx,tr⟩
  · exact (Regular.even_jumps hx lt same l r xs co rp (by omega) (by rw [mid,v]) g even).2
  · exact (Regular.even_jumps hx lt same l r (xs.trans (mul_comm _ _)) co.symm (by omega) rp
      (by rw [mid,v]) g even).2
  have z : ∃ Z n : ℕ, 0<Z ∧ 16∣Z ∧ V+B=2*(x+1)^4+Z*((x+1)^2-1)^2 ∧
      2^3196<Z^(1+4*n) ∧ (4*Z-25)^453<(Z^(1+4*n))^2 ∧
      Z^(1+4*n)≤V ∧ Z^(1+4*n)≤B := by
    rcases tr with a|a
    · obtain ⟨Z,n,p,d,f,_,_,_,_,_,_,_,_,_,_,_,_,_,t,k,b,e⟩ := a.parameters dx
      exact ⟨Z,n,p,d,f,t,k,b,e⟩
    obtain ⟨Z,n,p,d,f,_,_,_,_,_,_,_,_,_,_,_,_,_,t,k,e,b⟩ := a.parameters dx
    exact ⟨Z,n,p,d,(add_comm _ _).trans f,t,k,b,e⟩
  obtain ⟨Z,n,p,d,f,height,bound,v,b⟩ := z
  have big : (2^799)^8 < (x+1)^8 := by
    rw [←prod,show ((2:ℕ)^799)^8=2^3196*2^3196 by decide +kernel]
    exact Nat.mul_lt_mul_of_lt_of_le (height.trans_le v) (height.trans_le b).le
      ((Nat.pow_pos p).trans_le b)
  have vp : 1<V := Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←mid];omega)
  obtain ⟨U,left⟩ := l
  obtain ⟨W,right⟩ := r
  have high := Nat.le_of_dvd p d
  have div := trace_divisor hx lt left right mid c g high f
  have hl : 2^799<x+1 := lt_of_not_ge (fun a => big.not_ge (Nat.pow_le_pow_left a 8))
  refine ⟨(Nat.pow_le_pow_right (by decide) (by decide : 297≤799)).trans_lt hl,?_⟩
  have cost : (4*Z-25)^117<V^2 := (Nat.pow_le_pow_right (by omega : 0<4*Z-25)
    (by decide : 117≤453)).trans_lt (bound.trans_le (Nat.pow_le_pow_left v 2))
  exact Regular.of_small_divisor_odd (by decide : 0<58) hx vp left right mid div (by omega) cost

#print axioms even_multiplier_jumps
end ErdosWoods.Three.Benelux.Shared
