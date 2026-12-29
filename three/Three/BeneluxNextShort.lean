import Three.BeneluxNextFilter

/-! # Smaller base ranges in the low-height branch of the reverse-42 test -/

set_option autoImplicit false
set_option exponentiation.threshold 4096
namespace ErdosWoods.Three.Benelux.Next

theorem short_square {A I r D K : ℕ} (split : A^41 = r*D)
    (eq : K=A*r^2*I) (save : K*(D*I^41)^10 < 2^886) (top : K < 2^186) :
    A*I ≤ 15 := by
  have pay : (A*I)^83=K*(D*I^41)^2 := by
    rw [mul_pow,show A^83=A*(A^41)^2 by ring,split,eq]
    ring
  apply Nat.le_of_lt_succ
  apply (Nat.pow_lt_pow_iff_left (by decide : 415 ≠ 0)).mp
  calc
    _ = K^4*(K*(D*I^41)^10) := by rw [show 415=83*5 by decide,pow_mul,pay]; ring
    _ ≤ (2^186)^4*2^886 := Nat.mul_le_mul (Nat.pow_le_pow_left top.le _) save.le
    _ < _ := by decide

theorem short_cube {C J t E L : ℕ} (split : C^41 = t*E)
    (eq : L=C^2*t^3*J) (save : L*(E^2*J^41)^16 < 2^2135) (top : L < 2^404) :
    C^2*J ≤ 550 := by
  have pay : (C^2*J)^125=L^2*(E^2*J^41)^3 := by
    rw [mul_pow,show (C^2)^125=C^4*(C^41)^6 by ring,split,eq]
    ring
  apply (Nat.pow_le_pow_iff_left (by decide : 2000 ≠ 0)).mp
  calc
    _ = L^29*(L*(E^2*J^41)^16)^3 := by rw [show 2000=125*16 by decide,pow_mul,pay]; ring
    _ ≤ (2^404)^29*(2^2135)^3 := Nat.mul_le_mul (Nat.pow_le_pow_left top.le _)
      (Nat.pow_le_pow_left save.le _)
    _ ≤ _ := by decide

#print axioms short_square
#print axioms short_cube
end ErdosWoods.Three.Benelux.Next
