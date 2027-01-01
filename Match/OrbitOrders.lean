import Match.OrbitSign
import Match.MultiplierNinth

/-!
# Signed periods on neighbouring entries

At every retained modulus N, removing B from the neighbour, the positive
period is the original exponent and no power represents minus one. The
ninth-layer estimate suffices from X ≥ 2^79 B^5 or, for B no larger than
the part with tenfold growth, from X ≥ 2^211.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2200
namespace ErdosWoods.Three
open Benelux

namespace PowerSpacing
open Real Comparison.Orders

theorem retained {x y s B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (bp : 0<B)
    (bound : 2^79*B^5≤x+1 ∨ 2^211≤x+1 ∧ B≤highPart (x+1) (y+1)) :
    3*s*B^2 < x+1 := by
  let P := highPart (x+1) (y+1)
  have large : 3≤P := (match_high_split lt same div).1
  rcases bound with small|⟨high,part⟩
  · have hi : 2^61≤x+1 := (by decide : (2:ℕ)^61≤2^79).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos bp)).trans small)
    have cost : (s*P)^5<2^158*(x+1)^3 := (match_multiplier_ninth lt same div gap hi).1
    apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
    calc
      (3*s*B^2)^5 ≤ (s*P*B^2)^5 := by
        rw [mul_comm 3]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ large)) _
      _ = (s*P)^5*B^10 := by ring
      _ < 2^158*(x+1)^3*B^10 := Nat.mul_lt_mul_of_pos_right cost (by positivity)
      _ = (x+1)^3*(2^79*B^5)^2 := by ring
      _ ≤ (x+1)^3*(x+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
      _ = (x+1)^5 := by ring
  have fac : P∣x+1 := highPart_dvd _ _
  have paid : (x+1)*P^9∣y+1 := highPart_ninth (by omega) (by omega) (div 1 (by decide))
  have cost := ConcentratedSupport.ninth_cost lt same div gap (by omega) fac paid
  have lo := (ConcentratedSupport.gap_floor lt same div gap).2
  have ps := Nat.le_of_dvd (by omega : 0<s-2) (ConcentratedSupport.paid_gap lt (by omega) gap fac paid)
  have pp : 0<P := by omega
  have sp : 0<s := by omega
  have ld := log_le_log (by positivity : (0:ℝ)<(P:ℝ)^2)
    (show (P:ℝ)^2≤s by exact_mod_cast (show P^2≤s by omega))
  have lx := log_le_log (by positivity : (0:ℝ)<2^211)
    (show (2:ℝ)^211≤(x:ℝ)+1 by exact_mod_cast high)
  rw [log_pow] at ld lx
  have h : (3:ℝ)*s*(P:ℝ)^2<(x:ℝ)+1 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
    norm_num only [Nat.cast_ofNat] at ld lx ⊢
    linarith only [cost,ld,lx,log_two_gt_d9,log_three_lt_d9]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left part 2)).trans_lt
    (show 3*s*P^2<x+1 by exact_mod_cast h)

private theorem product {x y i k t s : ℕ} (lt : x<y) (hx : 2≤x)
    (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (v : y+i=(x+i)*t) :
    ∃ b : ℕ, b≤2*(x+k) ∧
      (b=x+k+1 ∨ b=x+k+2 ∨ b+1=x+k ∨ b+2=x+k) ∧ 2*t=2+s*(x+k)*b := by
  have cases : (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) ∨ (i=1 ∧ k=2) ∨ (i=2 ∧ k=1) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨x+2,by omega,by omega,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<x by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  · refine ⟨x+2,by omega,by omega,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  · refine ⟨x,by omega,by omega,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    linarith only [v,gap,Nat.sub_add_cancel lt.le]
  refine ⟨x,by omega,by omega,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
  linarith only [v,gap,Nat.sub_add_cancel lt.le]

end PowerSpacing

open private adjacent from Match.PowerOrder
open PowerSpacing

theorem match_signed_order {x y i k w j N B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (form : x+k=N*B)
    (bound : 2^79*B^5≤x+1 ∨ 2^211≤x+1 ∧ B≤highPart (x+1) (y+1)) :
    (∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d) ∧ (∀ d : ℕ, ¬N∣w^d+1) ∧ 2*j∣N.totient := by
  have pos : 1<w^j := by
    by_contra! h
    have u := Nat.mul_le_mul_left (x+i) h
    rw [←v,mul_one] at u
    omega
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e;rw [e,pow_zero] at pos;omega)
  have wp : 1<w := by
    by_contra! h
    have u := Nat.pow_le_pow_left h j
    rw [one_pow] at u
    omega
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have hx := (ConcentratedSupport.gap_floor lt same div gap).1
  have np : 0<N := Nat.pos_of_dvd_of_pos ⟨B,form⟩ (by omega)
  have bp : 0<B := Nat.pos_of_dvd_of_pos ⟨N,form.trans (mul_comm _ _)⟩ (by omega)
  have large : 3*s*B≤N := by
    apply Nat.le_of_mul_le_mul_right _ bp
    rw [←form,show 3*s*B*B=3*s*B^2 by ring]
    have := retained lt same div gap bp bound
    omega
  obtain ⟨b,two,side,e⟩ := PowerSpacing.product lt (by omega) hi hk adj gap v
  exact signed lo np bp form two side wp jp e
    ((adjacent lt (div k hk) v adj).of_dvd ⟨B,form⟩) large

theorem match_orbit_totient {x y w j : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (high : 2^79≤x+1) (v : y+1=(x+1)*w^j) :
    2*j ∣ Nat.gcd x.totient (x+2).totient :=
  Nat.dvd_gcd
    (match_signed_order (k:=0) (N:=x) (B:=1) lt same div (by decide) (by decide)
      (by decide) v (by simp) (.inl (by simpa using high))).2.2
    (match_signed_order (k:=2) (N:=x+2) (B:=1) lt same div (by decide) (by decide)
      (by decide) v (by simp) (.inl (by simpa using high))).2.2

#print axioms match_signed_order
#print axioms match_orbit_totient
end ErdosWoods.Three
