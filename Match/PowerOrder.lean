import Match.PowerSpacing

/-! # Recovering exponents from the smaller triple -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 1800
noncomputable section
namespace ErdosWoods.Three
open Benelux

namespace PowerSpacing

theorem order {s N B w j a b : ℕ} (lo : 1155≤s) (np : 0<N) (bp : 0<B)
    (form : a=N*B) (two : b≤2*a) (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (wp : 1<w) (jp : 0<j) (eq : 2*w^j=2+s*a*b) (per : w^j ≡ 1 [MOD N])
    (large : 3*s*B≤N) : ∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d := by
  let r := orderOf (w : ZMod N)
  have iff (d : ℕ) : w^d ≡ 1 [MOD N] ↔ r∣d := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
    exact orderOf_dvd_iff_pow_eq_one.symm
  obtain ⟨h,e⟩ := (iff j).mp per
  have rp : 0<r := Nat.pos_of_dvd_of_pos ⟨h,e⟩ jp
  have pos : 0<h := Nat.pos_of_dvd_of_pos ⟨r,by rw [e,mul_comm]⟩ jp
  have one : h=1 := by
    by_contra! n
    rw [e,pow_mul] at eq
    have zp := Nat.one_lt_pow rp.ne' wp
    exact no_root lo np bp form two side zp (by omega) eq
      ((Nat.modEq_iff_dvd' zp.le).mp ((iff r).mpr (dvd_refl _)).symm) large
  rw [one,mul_one] at e
  rw [e]
  exact iff

private theorem height {X B s : ℕ} (xp : 0<X) (h : s^5 < 2^155*X^3)
    (large : 2^85*B^5≤X) : 8*s*B^2<X := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 5≠0)).mp
  have bp : 0<B ∨ B=0 := by omega
  rcases bp with bp | rfl
  · calc
      (8*s*B^2)^5 = 2^15*s^5*B^10 := by ring
      _ < 2^15*(2^155*X^3)*B^10 := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left h (by decide)) (by positivity)
      _ = X^3*(2^85*B^5)^2 := by ring
      _ ≤ X^3*X^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left large _)
      _ = X^5 := by ring
  · simp [xp]

private theorem adjacent {x y i k T : ℕ} (lt : x<y) (div : x+k∣y+k)
    (v : y+i=(x+i)*T) (adj : i+1=k ∨ k+1=i) : T ≡ 1 [MOD x+k] := by
  have cp : (x+k).gcd (x+i)=1 := by
    rcases adj with rfl | rfl
    · rw [←add_assoc,Nat.gcd_comm,Nat.gcd_self_add_right]
      simp
    · rw [←add_assoc,Nat.gcd_self_add_right]
      simp
  apply Nat.ModEq.cancel_left_of_coprime cp
  rw [mul_one,←v]
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (by omega)).mpr
  rw [show y+i-(x+i)=y+k-(x+k) by omega]
  exact Nat.dvd_sub div (dvd_refl _)

end PowerSpacing

open PowerSpacing in
theorem match_power_order {x y i k w j N B : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (hi : i<3) (hk : k<3) (adj : i+1=k ∨ k+1=i)
    (v : y+i=(x+i)*w^j) (form : x+k=N*B)
    (bound : 2^85*B^5≤x+1 ∨ 2^260≤x+1 ∧ B≤highPart (x+1) (y+1)) :
    ∀ d : ℕ, w^d ≡ 1 [MOD N] ↔ j∣d := by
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
  have xp : 0<x := by
    have l : x∣y := div 0 (by decide)
    by_contra! h
    rw [show x=0 by omega,zero_dvd_iff] at l
    omega
  have np : 0<N := Nat.pos_of_dvd_of_pos ⟨B,form⟩ (by omega)
  have bp : 0<B := Nat.pos_of_dvd_of_pos ⟨N,form.trans (mul_comm _ _)⟩ (by omega)
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  have sm : 8*s*B^2<x+1 := by
    rcases bound with l|⟨l,b⟩
    · exact height (by omega) (Excess.heights lt same div (by omega) gap).2.1 l
    apply lt_of_le_of_lt _ ((match_multiplier lt same div gap).2.1 l)
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left b _)
  have large : 3*s*B≤N := by
    apply Nat.le_of_mul_le_mul_right _ bp
    rw [←form,show 3*s*B*B=3*(s*B^2) by ring]
    rw [mul_assoc] at sm
    omega
  have big : 2≤x := by
    have lb := Nat.le_mul_of_pos_right (8*s) (Nat.pow_pos (n:=2) bp)
    omega
  have per := (adjacent lt (div k hk) v adj).of_dvd (show N∣x+k from ⟨B,form⟩)
  have ex : ∃ b : ℕ, b≤2*(x+k) ∧
      (b=x+k+1 ∨ b=x+k+2 ∨ b+1=x+k ∨ b+2=x+k) ∧ 2*w^j=2+s*(x+k)*b := by
    have cases : (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) ∨ (i=1 ∧ k=2) ∨ (i=2 ∧ k=1) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨x+2,by omega,by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left xp
      linarith only [v,gap,Nat.sub_add_cancel lt.le]
    · refine ⟨x+2,by omega,by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
      linarith only [v,gap,Nat.sub_add_cancel lt.le]
    · refine ⟨x,by omega,by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
      linarith only [v,gap,Nat.sub_add_cancel lt.le]
    · refine ⟨x,by omega,by omega,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0<x+2 by omega)
      linarith only [v,gap,Nat.sub_add_cancel lt.le]
  obtain ⟨b,two,side,eq⟩ := ex
  exact order lo np bp form two side wp jp eq per large

#print axioms match_power_order
end ErdosWoods.Three
