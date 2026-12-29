import Three.BeneluxReverseCost

/-!
# Quadratic quotient from a central cube

Put X = x+1, Y = y+1 and X³ = A Y. Reverse squares at the two
endpoints imply X²−1 divides 4(A−1)². If the quotient m is positive,
the relation A ∣ X³ forces A² ∣ (m+4)³. This is incompatible with
the lower height supplied by the three gcds.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Center

theorem residue {X Y A N m : ℕ} (ha : 1 ≤ A) (ea : X^3 = Y*A)
    (en : X^2 = N+1) (em : N*m = 4*(A-1)^2) : A^2 ∣ (m+4)^3 := by
  have core : m+4+4*A^2 = m*X^2 + 8*A := by
    have step : (A-1)^2 + 2*A = A^2+1 := by
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [Nat.add_sub_cancel_left]
      ring
    nlinarith only [em,step,congrArg (fun w : ℕ => m*w) en]
  have ga := Nat.gcd_dvd_left A (X^2)
  have gx := Nat.gcd_dvd_right A (X^2)
  have dv : A.gcd (X^2) ∣ m+4 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (ga.trans
      (dvd_pow_self A (by decide : 2 ≠ 0))) 4)).mpr
    rw [core]
    exact dvd_add (dvd_mul_of_dvd_right gx _) (dvd_mul_of_dvd_right ga _)
  apply dvd_trans _ (pow_dvd_pow_of_dvd dv 3)
  rw [← Nat.pow_gcd_pow,← pow_mul, Nat.mul_comm 2 3,pow_mul,ea]
  exact Nat.dvd_gcd (pow_dvd_pow _ (by decide)) (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _)

private theorem height {X Y L G e : ℕ} (pair : 11*X^2 ≤ 2*L^2)
    (cost : 9*e^3*Y ≤ (2*G)^3) (prod : L*G < e*Y) : 14*X^3 < Y^2 := by
  have h : (9*e^3*Y)^2*(11*X^2)^3 < 512*(e*Y)^6 := by
    calc
      _ ≤ ((2*G)^3)^2*(2*L^2)^3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left cost 2) (Nat.pow_le_pow_left pair 3)
      _ = 512*(L*G)^6 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left prod (by decide)) (by decide)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=512*e^6*Y^2)
  nlinarith only [h,Nat.zero_le (X^6*e^6*Y^2)]

theorem impossible {X Y A N m L G e : ℕ} (hx : 512 ≤ X) (ha : 1 < A)
    (ea : X^3 = Y*A) (en : X^2 = N+1) (em : N*m = 4*(A-1)^2)
    (pair : 11*X^2 ≤ 2*L^2) (cost : 9*e^3*Y ≤ (2*G)^3) (prod : L*G < e*Y) :
    False := by
  have mp : 0 < m := by
    by_contra! low
    have pos := Nat.pow_pos (show 0 < A-1 by omega) (n:=2)
    rw [show m = 0 by omega,mul_zero] at em
    omega
  have upper : N*m < 4*A^2 := by
    rw [em]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
  have h := height pair cost prod
  have lo := Nat.pow_le_pow_left hx 2
  have hN : 6*X^2 ≤ 7*N := by omega
  have small : 3*m ≤ X := by
    have a := Nat.mul_le_mul_right (N*m) h.le
    have b := Nat.mul_le_mul_right (Y^2) upper.le
    have c := Nat.mul_le_mul_right (2*X^3*m) hN
    have d := congrArg (fun z : ℕ => z^2) ea
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*X^5 from Nat.mul_pos (by decide)
      (Nat.pow_pos (by omega)))
    nlinarith only [a,b,c,d]
  have top := Nat.le_of_dvd (Nat.pow_pos (show 0 < m+4 by omega)) (residue ha.le ea en em)
  by_cases big : 20 ≤ m
  · have h₁ := Nat.pow_le_pow_left (show 5*(m+4) ≤ 6*m by omega) 3
    have h₂ := Nat.pow_le_pow_left small 2
    have h₃ := Nat.pow_le_pow_left mp 2
    have h₄ : 8*m^2 ≤ N := by nlinarith only [h₂,h₃,en]
    nlinarith only [top,h₁,Nat.mul_le_mul_right m h₄,upper,Nat.zero_le (m^3)]
  · have h₁ := Nat.pow_le_pow_left (show m+4 ≤ 24 by omega) 3
    have h₂ := Nat.mul_le_mul_left N mp
    omega

#print axioms impossible
end ErdosWoods.Three.Benelux.Reverse.Center
