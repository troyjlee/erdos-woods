import Match.OrbitJointPeriod

/-!
# Signed injection of the divisor set

Modulo the least common multiple of the outer entries, the center
quotient V is one. The residues of its positive divisors, up to a
common sign, have just this one collision between 1 and V.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three.PowerSpacing
open private signed_sum from Match.OrbitJointPeriod

theorem divisor_spacing {s V N u v : ℕ}
    (bound : V≤1+s*N) (per : V ≡ 1 [MOD N]) (high : (2*s+2)^2+1<N)
    (du : u∣V) (dv : v∣V) (lt : u<v) (proper : v<V)
    (sign : u ≡ v [MOD N] ∨ N∣u+v) : False := by
  have vp : 0<V := by omega
  have up := Nat.pos_of_dvd_of_pos du vp
  let g := v.gcd u
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gv : g∣v := Nat.gcd_dvd_left _ _
  have gu : g∣u := Nat.gcd_dvd_right _ _
  let A := v/g
  let B := u/g
  have hv : g*A=v := Nat.mul_div_cancel' gv
  have hu : g*B=u := Nat.mul_div_cancel' gu
  have ab : B<A := Nat.lt_of_mul_lt_mul_left (a:=g) (by rw [hv,hu];exact lt)
  have bp : 0<B := Nat.pos_of_mul_pos_left (hu.symm ▸ up : 0<g*B)
  have av : A∣V := (Nat.div_dvd_of_dvd gv).trans dv
  have bv : B∣V := (Nat.div_dvd_of_dvd gu).trans du
  have cp : A.Coprime B := Nat.coprime_div_gcd_div_gcd gpos
  have vc : V.Coprime N := Nat.coprime_of_mul_modEq_one 1 (by simpa using per)
  have cg := (vc.of_dvd_left (gv.trans dv)).symm
  have sig : A ≡ B [MOD N] ∨ N∣A+B := by
    rcases sign with h|h
    · exact Or.inl (Nat.ModEq.cancel_left_of_coprime cg (by rw [hv,hu];exact h.symm))
    exact Or.inr (cg.dvd_of_dvd_mul_left (by rw [mul_add,hv,hu,add_comm];exact h))
  let C := V/A
  have ac : A*C=V := Nat.mul_div_cancel' av
  have sm : A<V := (Nat.le_of_dvd (by omega) (Nat.div_dvd_of_dvd gv)).trans_lt proper
  have cp' : 1<C := by
    by_contra! le
    have := Nat.mul_le_mul_left A le
    rw [mul_one,ac] at this
    omega
  have bc := Nat.le_of_dvd cp'.pos (cp.symm.dvd_of_dvd_mul_left
    (show B∣A*C by rw [ac];exact bv))
  have pos : 0<A := by omega
  have nd := joint_spacing pos bp cp' ab.ne' (ac.symm ▸ bound : A*C≤1+s*N)
    (by rw [ac];exact per) sig
  have large : 2*s+2 < B := by
    by_contra! sm'
    nlinarith only [nd,Nat.mul_le_mul_left (s+2) sm',high]
  have sum := signed_sum pos ab.ne' sig
  have nj : 2<N := by have := Nat.pow_le_pow_left (show 2≤2*s+2 by omega) 2; omega
  linarith only [Nat.mul_le_mul_left (2*s+2) sum,Nat.mul_le_mul_right B (large.trans ab).le,
    Nat.mul_le_mul_right A large.le,Nat.mul_le_mul_left A bc,ac,bound,nj]

end ErdosWoods.Three.PowerSpacing

namespace ErdosWoods.Three
open PowerSpacing
open private adjacent from Match.PowerOrder

theorem match_divisor_spacing {x y V u v : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1) (q : y+1=(x+1)*V)
    (du : u∣V) (dv : v∣V) (small : u<v) (proper : v<V) :
    ¬u ≡ v [MOD x.lcm (x+2)] ∧ ¬x.lcm (x+2)∣u+v := by
  obtain ⟨s,_,gap,_⟩ := high_data lt same div
  have cost := mixed_height lt same div gap high
  have av : V ≡ 1 [MOD x] := adjacent lt (div 0 (by decide)) q (by decide)
  have bv : V ≡ 1 [MOD x+2] := adjacent lt (div 2 (by decide)) q (by decide)
  have pos : 1≤V := by omega
  have per : V ≡ 1 [MOD x.lcm (x+2)] := by
    exact ((Nat.modEq_iff_dvd' pos).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' pos).mp av.symm) ((Nat.modEq_iff_dvd' pos).mp bv.symm))).symm
  have gd : x.gcd (x+2)∣2 := (Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr
    (Nat.gcd_dvd_right _ _)
  have hd : x*(x+2)≤2*x.lcm (x+2) := by
    rw [←Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) gd)
  have id : 2*V=2+s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [gap,Nat.sub_add_cancel lt.le,q]
  have bound : V≤1+s*x.lcm (x+2) := by linarith only [id,Nat.mul_le_mul_left s hd]
  have lim : (2*s+2)^2+1 < x.lcm (x+2) := by
    have e := Nat.pow_le_pow_left (show 3*(2*s+2)≤2*x by omega) 2
    linarith only [e,hd,high,Nat.zero_le (x^2)]
  exact not_or.mp (divisor_spacing bound per lim du dv small proper)

#print axioms match_divisor_spacing
end ErdosWoods.Three
