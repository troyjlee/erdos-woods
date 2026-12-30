import Three.BeneluxMassSize
import Three.BeneluxSeventhBothCenter

/-! # Bounds for the odd multiplier using the sum of the two complementary factors -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared Seventh

theorem restrict {V B H : ℕ} (d : V ∣ H^4*B^27) :
    V ∣ (V.gcd H)^4*(V.gcd B)^27 := by
  refine (Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr d).trans (Nat.mul_dvd_mul ?_ ?_)
  · rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by decide)))
      (Nat.gcd_dvd_right _ _)
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_pow_self _ (by decide)))
    (Nat.gcd_dvd_right _ _)

private theorem cost {X V B H : ℕ} {s A : ℤ} (high : 1000≤X)
    (prod : V*B=X^8) (vp : 0<V) (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (power : (A+8)^15<2^30*(X:ℤ)^4)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2)
    (xo : ¬2∣X) (hp : 0<H) (d : V ∣ H^4*B^27) : X<2^175*H^8 := by
  have h : 1<(X:ℤ)^2 := by
    have x : 1000≤(X:ℤ) := by omega
    nlinarith only [x]
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have e := (pair_criterion h (by omega) pr v (A:=A)).mpr (by rw [←pow_mul];exact sum)
  have pa : 0<A := by omega
  have px : 0<(X:ℤ) := by omega
  have vp' : 0<(V:ℤ) := by omega
  have upper : 4*(B:ℤ)≤(A+8)*(X:ℤ)^4 := by
    have u := pow_le_pow_left₀ (by omega : 0≤(X:ℤ)^2-1)
      (by omega : (X:ℤ)^2-1≤(X:ℤ)^2) 2
    linarith only [sum,vp',mul_le_mul_of_nonneg_left u pa.le]
  have low : 4*(X:ℤ)^4≤(A+8)*V := by
    apply le_of_mul_le_mul_right _ (by positivity : 0<(X:ℤ)^4)
    linarith only [pr,mul_le_mul_of_nonneg_left upper vp'.le]
  have dh := Nat.gcd_dvd_left V H
  have oh : ¬2∣V.gcd H := by
    intro k
    apply xo
    apply Nat.prime_two.dvd_of_dvd_pow (n:=8)
    rw [←prod]
    exact dvd_mul_of_dvd_left (k.trans dh) B
  have gp := Nat.gcd_pos_of_pos_left H vp
  have hd : (V:ℤ) ∣ (↑(V.gcd H):ℤ)^4*A^27 :=
    dvd_trans (by exact_mod_cast restrict d :
      (V:ℤ) ∣ (↑(V.gcd H):ℤ)^4*(↑(V.gcd B):ℤ)^27)
      (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (common_parameter prod sum) 27))
  have g := lower ap (by omega) (by omega) (by omega) (by omega) vp' power low v e hd
  have a : X<2^175*(V.gcd H)^8 := by exact_mod_cast g
  exact lt_of_lt_of_le a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd hp (Nat.gcd_dvd_right _ _)) _))

theorem odd_cost {X V B : ℕ} {s t A : ℤ} (high : 1000≤X)
    (lo : 74≤s) (tl : 74≤t) (par : s%2=1) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1)) (w : 2*(B:ℤ)=2+t*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (e : (2*(X:ℤ)^2+2-s)^2=A*V) :
    (V.gcd B)^15<2^30*X^4 ∧
    ∀ H : ℕ, 0<H → (V∣H^4*B^27 ∨ B∣H^4*V^27) → X<2^175*H^8 := by
  have pos : 0<X := by omega
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  have bp : 0<B := Nat.pos_of_mul_pos_left (prod ▸ (by positivity : 0<X^8))
  have xp : 1<X^2 := by nlinarith
  have pr : (V:ℤ)*B=((X:ℤ)^2)^4 := by rw [←pow_mul];exact_mod_cast prod
  have h : 1<(X:ℤ)^2 := by exact_mod_cast xp
  have sum := (pair_criterion h (by omega) pr v).mp e
  rw [←pow_mul,show 2*2=4 by decide] at sum
  obtain ⟨_,_,u,ul,parity,sm,law⟩ :=
    odd_orientation (by omega) (by omega) (by omega) lo tl par pr v w (by omega : 0≤A) e
  obtain ⟨f,g,fp,gp,og,cross,gu,rel,ht⟩ := tight_steps (by omega) ul ap res parity sm law
  have lim := tight_height safe ap res fp gp og cross gu rel ht
  have xo : ¬2∣X := by
    rintro ⟨r,hr⟩
    have z : (X:ℤ)=2*r := by exact_mod_cast hr
    have t : s*((X:ℤ)^2-1)=4*(s*(r:ℤ)^2)-s := by rw [z];ring
    omega
  constructor
  · have gd := common_parameter prod sum
    have gl := Int.le_of_dvd (by omega : 0<A) gd
    have g := lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
      (show (↑(V.gcd B):ℤ)≤A+8 by omega) 15) lim
    exact_mod_cast g
  intro H hp hd
  rcases hd with d|d
  · exact cost high prod vp v ap res lim sum xo hp d
  exact cost high ((mul_comm _ _).trans prod) bp w ap res lim
    (by rw [add_comm (B:ℤ)];exact sum) xo hp d

#print axioms odd_cost
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
