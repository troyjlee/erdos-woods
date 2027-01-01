import Match.OrbitLong

/-!
# Simultaneous periods at both endpoints

A common signed period, with the same sign at both endpoints, is a
signed period modulo their lcm. Here even the elementary spacing of a
residue and its complementary factor gives a quadratic bound on X,
with the cofactor entering to the first power after division of periods.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2000

namespace ErdosWoods.Three
namespace PowerSpacing

private theorem signed_sum {A B N : ℕ} (pos : 0<A) (ne : A≠B)
    (sign : A ≡ B [MOD N] ∨ N∣A+B) : N≤A+B := by
  rcases sign with h|h
  · by_contra! n
    exact ne (h.eq_of_lt_of_lt (by omega) (by omega))
  exact Nat.le_of_dvd (by omega) h

theorem joint_spacing {A B C s N : ℕ}
    (ap : 0<A) (bp : 0<B) (cp : 1<C) (ne : A≠B)
    (bound : A*C ≤ 1+s*N) (per : A*C ≡ 1 [MOD N])
    (sign : A ≡ B [MOD N] ∨ N∣A+B) : N≤(s+2)*B+1 := by
  have l := signed_sum ap ne sign
  have h : B*C ≡ 1 [MOD N] ∨ N∣B*C+1 := by
    rcases sign with h|h
    · exact Or.inl ((h.mul_right C).symm.trans per)
    right
    rw [add_comm]
    exact ((per.add_right (B*C)).dvd_iff dvd_rfl).mp (by
      simpa only [add_mul] using dvd_mul_of_dvd_left h C)
  have c := cp.trans_le (Nat.le_mul_of_pos_left C bp)
  have v := signed_sum (by omega : 0<B*C) c.ne' h
  by_contra! big
  have cl : s+2≤C := by
    by_contra! hf
    linarith only [v,big,Nat.mul_le_mul_left B hf.le]
  linarith only [big,bound,Nat.mul_le_mul_left (s+2) l,Nat.mul_le_mul_left A cl,
    show 0<(s+2)*B by positivity]

theorem joint_period {p j W k s N : ℕ}
    (pp : 1<p) (jp : 0<j) (wp : 1<W) (co : p.Coprime W)
    (kp : 0<k) (bound : p^j*W ≤ 1+s*N) (per : p^j*W ≡ 1 [MOD N])
    (sign : p^k ≡ 1 [MOD N] ∨ N∣p^k+1) : N≤(s+2)*W^(k/j)+1 := by
  obtain ⟨e,big,ne,_⟩ := split_period pp jp wp co kp
  have h := reduce_period per sign
  rw [e] at bound per
  exact joint_spacing (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) big ne bound per h

end PowerSpacing
open PowerSpacing
open private adjacent from Match.PowerOrder

theorem match_joint_period {x y p j W k s : ℕ} (lt : x<y)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (v : y+1=(x+1)*(p^j*W)) (pp : 1<p) (jp : 0<j) (wp : 1<W)
    (co : p.Coprime W) (kp : 0<k)
    (sign : p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) :
    (x+1)^2 ≤ 2*(s+2)*W^(k/j)+3 := by
  have av : p^j*W ≡ 1 [MOD x] := adjacent lt (div 0 (by decide)) v (by decide)
  have bv : p^j*W ≡ 1 [MOD x+2] := adjacent lt (div 2 (by decide)) v (by decide)
  have pos : 1≤p^j*W := wp.le.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have per : p^j*W ≡ 1 [MOD x.lcm (x+2)] := by
    exact ((Nat.modEq_iff_dvd' pos).mpr
      (Nat.lcm_dvd ((Nat.modEq_iff_dvd' pos).mp av.symm) ((Nat.modEq_iff_dvd' pos).mp bv.symm))).symm
  have gd : x.gcd (x+2)∣2 := (Nat.dvd_add_iff_right (Nat.gcd_dvd_left _ _)).mpr
    (Nat.gcd_dvd_right _ _)
  have hd : x*(x+2)≤2*x.lcm (x+2) := by
    rw [←Nat.gcd_mul_lcm]
    exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) gd)
  have id : 2*(p^j*W)=2+s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [gap,Nat.sub_add_cancel lt.le,v]
  have bound : p^j*W≤1+s*x.lcm (x+2) := by linarith only [id,Nat.mul_le_mul_left s hd]
  have h := joint_period pp jp wp co kp bound per sign
  linarith only [h,hd]

theorem match_joint_long {x y p j W k : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1)
    (v : y+1=(x+1)*(p^j*W)) (pp : 1<p) (jp : 0<j) (wp : 1<W)
    (co : p.Coprime W) (kp : 0<k)
    (sign : p^k ≡ 1 [MOD x.lcm (x+2)] ∨ x.lcm (x+2)∣p^k+1) :
    x+1 < W^(k/j) := by
  obtain ⟨s,_,gap,_⟩ := high_data lt same div
  have h := match_joint_period lt div gap v pp jp wp co kp sign
  have cost := mixed_height lt same div gap high
  by_contra! he
  linarith only [h,high,Nat.mul_le_mul (show 2*(s+2)≤x by omega) he]

#print axioms match_joint_period
#print axioms match_joint_long
end ErdosWoods.Three
