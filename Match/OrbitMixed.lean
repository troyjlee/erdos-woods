import Match.OrbitOrders

/-!
# Signed separation of proper divisors

A quotient of matching entries need not be a prime power. Still, no
nontrivial proper factor can give either sign of one at an adjacent
modulus. This rules out every short signed period of a concentrated
factor, even when a complementary factor remains.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

namespace ErdosWoods.Three
open Benelux

namespace PowerSpacing

theorem mixed_height {x y s : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s)
    (high : 2^80≤x+1) : 7*s < 2*(x+1) := by
  let P := highPart (x+1) (y+1)
  have large : 3≤P := (match_high_split lt same div).1
  have cost : (s*P)^5<2^158*(x+1)^3 := (match_multiplier_ninth lt same div gap (by omega)).1
  apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
  apply Nat.lt_of_mul_lt_mul_left (a:=3^5)
  calc
    3^5*(7*s)^5 = 7^5*(s*3)^5 := by ring
    _ ≤ 7^5*(s*P)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left s large) _)
    _ < 7^5*(2^158*(x+1)^3) := Nat.mul_lt_mul_of_pos_left cost (by decide)
    _ = (7^5*2^158)*(x+1)^3 := by ring
    _ ≤ (3^5*2^5*(2^80)^2)*(x+1)^3 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ (3^5*2^5*(x+1)^2)*(x+1)^3 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _))
    _ = 3^5*(2*(x+1))^5 := by ring

private theorem no_grid {u v a b s : ℕ} (up : 0<u) (vp : 0<v)
    (lo : 1155≤s) (large : 3*s+4≤a)
    (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (id : 2*(u*v)*a+2*(u+v)=s*b ∨ 2*(u*v)*a=s*b+2*(u+v)) : False := by
  have sum : u+v ≤ u*v+1 := by nlinarith
  have ub : s*b≤s*a+2*s := by linarith only [Nat.mul_le_mul_left s (show b≤a+2 by omega)]
  have lb : s*a≤s*b+2*s := by linarith only [Nat.mul_le_mul_left s (show a≤b+2 by omega)]
  have h : 2*(u*v)=s := by
    rcases lt_trichotomy (2*(u*v)) s with h|h|h
    · have z := Nat.mul_le_mul_right a (show 2*(u*v)+1≤s by omega)
      rw [add_mul,one_mul] at z
      omega
    · exact h
    have z := Nat.mul_le_mul_right (a-1) (show s+1≤2*(u*v) by omega)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,add_mul,one_mul] at z
    omega
  rw [h] at id
  have g : 2*(u+v)=s := by
    rcases side with e|e|e|e
    · rw [e,mul_add s a,mul_one] at id
      omega
    · rw [e,mul_add s a,mul_two] at id
      omega
    · rw [←e,mul_add,mul_one] at id
      omega
    · rw [←e,mul_add,mul_two] at id
      omega
  have hu : 2≤u := by
    by_contra! hh
    rw [show u=1 by omega,one_mul] at h
    omega
  have hv : 2≤v := by
    by_contra! hh
    rw [show v=1 by omega,mul_one] at h
    omega
  have hz := Nat.mul_le_mul_left u hv
  have z := Nat.mul_le_mul_right (v-2) hu
  rw [Nat.mul_sub,Nat.mul_sub] at z
  omega

theorem proper_factor {z w a b s : ℕ} (lo : 1155≤s) (large : 3*s+4≤a)
    (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (zp : 1<z) (wp : 1<w) (eq : 2*(z*w)=2+s*a*b) (per : z*w ≡ 1 [MOD a]) :
    ¬z ≡ 1 [MOD a] ∧ ¬a∣z+1 := by
  constructor
  · intro hz
    have hw : w ≡ 1 [MOD a] := by simpa using (hz.mul_right w).symm.trans per
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' zp.le).mp hz.symm
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' wp.le).mp hw.symm
    have up : 0<u := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact hu⟩ (by omega : 0<z-1)
    have vp : 0<v := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact hv⟩ (by omega : 0<w-1)
    apply no_grid up vp lo large side
    left
    apply Nat.eq_of_mul_eq_mul_left (show 0<a by omega)
    rw [show z=a*u+1 by omega,show w=a*v+1 by omega] at eq
    linarith only [eq]
  · intro hz
    have hw : a∣w+1 := by
      rw [add_comm]
      exact ((per.add_right w).dvd_iff dvd_rfl).mp (by
        simpa only [add_mul,one_mul] using dvd_mul_of_dvd_left hz w)
    obtain ⟨u,hu⟩ := hz
    obtain ⟨v,hv⟩ := hw
    have up : 0<u := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact hu⟩ (by omega : 0<z+1)
    have vp : 0<v := Nat.pos_of_dvd_of_pos ⟨a,by rw [mul_comm];exact hv⟩ (by omega : 0<w+1)
    apply no_grid up vp lo large side
    right
    apply Nat.eq_of_mul_eq_mul_left (show 0<a by omega)
    have t : a*u*(a*v)=(z+1)*(w+1) := by rw [←hu,←hv]
    linarith only [eq,t,hu,hv]

end PowerSpacing

open PowerSpacing
open private product from Match.OrbitOrders
open private adjacent from Match.PowerOrder

theorem match_proper_factor {x y i k z w : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^80≤x+1)
    (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*(z*w)) (zp : 1<z) (wp : 1<w) :
    ¬z ≡ 1 [MOD x+k] ∧ ¬x+k∣z+1 := by
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have h := mixed_height lt same div gap high
  obtain ⟨b,_,side,eq⟩ := product lt (by omega) hi hk adj gap v
  exact proper_factor lo (by omega) side zp wp eq (adjacent lt (div k hk) v adj)

#print axioms match_proper_factor
end ErdosWoods.Three
