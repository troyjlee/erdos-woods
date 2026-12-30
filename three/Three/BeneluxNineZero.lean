import Three.BeneluxEightZero

/-!
# Vanishing of the third remainder in the ninth-power test

The forced factorization has relatively prime factors
P = w²−w+1 and wP+w−1. The first cannot be a square.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem nonsquare {X t : ℕ} (tp : 0<t)
    (e : X^2=(t^2+t+1)*((t+1)*(t^2+t+1)+t)) : False := by
  let P := t^2+t+1
  have co : P.Coprime ((t+1)*P+t) := by
    apply Nat.coprime_of_dvd
    intro p hp hd dv
    have pt : p ∣ t := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd (t+1))).mpr dv
    have dd := dvd_add (dvd_pow pt (by decide : 2≠0)) pt
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right dd).mpr hd)
  obtain ⟨r,hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) e.symm
  unfold P at hr
  rcases le_or_gt r t with a | a
  · nlinarith only [hr,tp,Nat.pow_le_pow_left a 2]
  · nlinarith only [hr,tp,Nat.pow_le_pow_left (show t+1≤r by omega) 2]

theorem zero {X A b s : ℤ} (xp : 0<X) (bp : 0<b)
    (eq : (b*s+16)*256=(b+8)^4) (m : 16*s-8*(b+16)=A*b)
    (h : (A+8)*s-b-24=X^2*8) : False := by
  have e : 16*A=(b+16)^2 := by
    apply mul_right_cancel₀ (show b^2≠0 by positivity)
    linarith only [eq,congrArg (fun u : ℤ => 16*b*u) m]
  have four : (4:ℤ)∣b+16 := by
    apply (Int.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp
    rw [←e]
    exact ⟨A,by ring⟩
  obtain ⟨w,hw⟩ := four
  have a : A=w^2 := by rw [hw] at e;linarith only [e]
  have two : (2:ℤ)∣w := by
    apply Int.prime_two.dvd_of_dvd_pow (n:=3)
    have f : 4*s-8*w+4*w^2=w^3 := by
      rw [a] at m
      linarith only [m,congrArg (fun u : ℤ => w^2*u) hw,hw]
    rw [←f]
    exact ⟨2*s-4*w+2*w^2,by ring⟩
  obtain ⟨q,hq⟩ := two
  have bq : b=8*q-16 := by omega
  have aq : A=4*q^2 := by rw [a,hq];ring
  have sq : s=2*q*(q^2-2*q+2) := by
    rw [aq,bq] at m
    linarith only [m]
  rw [aq,bq,sq] at h
  have id : X^2=((q-1)^2+(q-1)+1)*(((q-1)+1)*((q-1)^2+(q-1)+1)+(q-1)) := by
    linarith only [h]
  apply nonsquare (X:=X.toNat) (t:=(q-1).toNat) (by omega)
  zify
  rw [Int.toNat_of_nonneg xp.le,Int.toNat_of_nonneg (by omega : 0≤q-1)]
  exact id

#print axioms zero
end ErdosWoods.Three.Benelux.Dividing.Nine
