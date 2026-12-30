import Three.BeneluxMassExpansion

/-!
# Charge the exact fourth power of the exceptional part

For V B = X⁸ put H=X²/gcd(X²,B⁷). Prime by prime,
4v(H)=max(v(V)−27v(B),0). Thus V divides H⁴ B²⁷.
In the other direction a bound V ∣ B³¹ forces H³¹ ∣ V.
The same calculation at the next order gives H³⁵ ∣ V².
-/

set_option autoImplicit false
set_option exponentiation.threshold 8000
set_option maxHeartbeats 3000000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass
open Shared

theorem measure {X V B : ℕ} (xp : 0<X) (prod : V*B=X^8) :
    ∃ H : ℕ, 0<H ∧ V∣H^4*B^27 ∧
       (V∣B^31 → H^31∣V) ∧ (V∣B^35 → H^35∣V^2) := by
  let H := X^2/(X^2).gcd (B^7)
  have hp : 0<H := (numerator (b:=B^7) (show 0<X^2 by positivity)).1
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
  have bp : 0<B := Nat.pos_of_mul_pos_left (prod ▸ (by positivity : 0<X^8))
  have eq (p : ℕ) : 4*H.factorization p=V.factorization p-27*B.factorization p := by
    have a := congrArg (fun u : ℕ => u.factorization p) prod
    rw [Nat.factorization_mul vp.ne' bp.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at a
    unfold H
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (by positivity) (by positivity),
      Finsupp.tsub_apply,Finsupp.inf_apply]
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega
  refine ⟨H,hp,?_,?_,?_⟩
  · rw [←Nat.factorization_le_iff_dvd vp.ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    intro p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply]
    have := eq p
    omega
  · intro d
    rw [←Nat.factorization_le_iff_dvd (by positivity) vp.ne']
    intro p
    have h := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr d p
    simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h ⊢
    have := eq p
    omega
  intro d
  rw [←Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  have h := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr d p
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h ⊢
  have := eq p
  omega

theorem linear {X V B : ℕ} {A s : ℤ} (high : 1000≤X) (prod : V*B=X^8)
    (v : 2*(V:ℤ)=2+s*((X:ℤ)^2-1))
    (ap : 129≤A) (res : A%8=1) (height : (A+8)^8 < 2^31*(X:ℤ)^2)
    (sum : 4*((V:ℤ)+B)=8*(X:ℤ)^4+A*((X:ℤ)^2-1)^2) (xo : ¬2∣X) :
    4*(X:ℤ)^4≤(A+8)*V ∧ (2*(X:ℤ)^2+2-s)^2=A*V ∧
    (V∣B^31 → A^31<2^(34*31)*V) ∧
    (V∣B^35 → A^35<2^(34*35)*(V:ℤ)^2) := by
  have xp : 0<X := by omega
  obtain ⟨H,hp,d,c₁,c₂⟩ := measure xp prod
  have vp : 0<V := Nat.pos_of_mul_pos_right (prod ▸ (by positivity : 0<X^8))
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
  have g := linear7 ap (by omega) vp' v e height low (by omega) (by omega) hd
  have u := Nat.le_of_dvd hp (Nat.gcd_dvd_right V H)
  have cost : A<2^34*(H:ℤ) := by omega
  refine ⟨low,e,?_,?_⟩
  · intro dd
    have lim : (H:ℤ)^31≤V := by exact_mod_cast Nat.le_of_dvd vp (c₁ dd)
    have a := pow_lt_pow_left₀ cost pa.le (by decide : 31≠0)
    rw [mul_pow,←pow_mul] at a
    exact a.trans_le (mul_le_mul_of_nonneg_left lim (by positivity))
  intro dd
  have lim : (H:ℤ)^35≤(V:ℤ)^2 := by exact_mod_cast Nat.le_of_dvd (Nat.pow_pos vp) (c₂ dd)
  have a := pow_lt_pow_left₀ cost pa.le (by decide : 35≠0)
  rw [mul_pow,←pow_mul] at a
  exact a.trans_le (mul_le_mul_of_nonneg_left lim (by positivity))

#print axioms measure
#print axioms linear
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
