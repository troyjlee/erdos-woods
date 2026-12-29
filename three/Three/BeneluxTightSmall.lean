import Three.BeneluxTightFilter

/-! # Bounding the small parameters after applying the residual tests -/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

theorem small_square {A I r D K : ℕ} (split : A^40 = r*D)
    (eq : K=A*r^2*I) (top : K < 2^300)
    (save : K*(D*I^40)^4 < 2^340 ∨ (K*(D*I^40)^6 < 2^520 ∧ K < 2^180)) :
    A*I ≤ 16 := by
  have pay : (A*I)^81=K*(D*I^40)^2 := by
    rw [mul_pow,show A^81=A*(A^40)^2 by ring,split,eq]
    ring
  rcases save with h|⟨h,b⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 162 ≠ 0)).mp
    calc
      _ = K*(K*(D*I^40)^4) := by rw [show 162=81*2 by decide,pow_mul,pay];ring
      _ ≤ 2^300*2^340 := Nat.mul_le_mul top.le h.le
      _ ≤ _ := by decide
  · apply (Nat.pow_le_pow_iff_left (by decide : 243 ≠ 0)).mp
    calc
      _ = K^2*(K*(D*I^40)^6) := by rw [show 243=81*3 by decide,pow_mul,pay];ring
      _ ≤ (2^180)^2*2^520 := Nat.mul_le_mul (Nat.pow_le_pow_left b.le _) h.le
      _ ≤ _ := by decide

theorem small_cube {C J t E L : ℕ} (split : C^40 = t*E)
    (eq : L=C^2*t^3*J) (top : L < 2^695)
    (save : L*(E^2*J^40)^6 < 2^766 ∨ (L*(E^2*J^40)^9 < 2^1174 ∧ L < 2^400)) :
    C^2*J ≤ 58^2 := by
  have pay : (C^2*J)^122=L^2*(E^2*J^40)^3 := by
    rw [mul_pow,show (C^2)^122=C^4*(C^40)^6 by ring,split,eq]
    ring
  rcases save with h|⟨h,b⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 244 ≠ 0)).mp
    calc
      _ = L^3*(L*(E^2*J^40)^6) := by rw [show 244=122*2 by decide,pow_mul,pay];ring
      _ ≤ (2^695)^3*2^766 := Nat.mul_le_mul (Nat.pow_le_pow_left top.le _) h.le
      _ ≤ _ := by decide
  · apply (Nat.pow_le_pow_iff_left (by decide : 366 ≠ 0)).mp
    calc
      _ = L^5*(L*(E^2*J^40)^9) := by rw [show 366=122*3 by decide,pow_mul,pay];ring
      _ ≤ (2^400)^5*2^1174 := Nat.mul_le_mul (Nat.pow_le_pow_left b.le _) h.le
      _ ≤ _ := by decide

#print axioms small_square
#print axioms small_cube
end ErdosWoods.Three.Benelux.Tight
