import Three.BeneluxNextTraversal
import Three.BeneluxNextShort

/-!
# Coverage of the divisor caps for the reverse 42 traversal

Replace each quotient-residual product by a monomial in the base,
divisor and scale. An integral root bound then limits the divisor
before enumeration. The second alternative only applies at small bases.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Next.Traversal

private theorem root_cap {a d i m n e p q h k : ℕ}
    (ha : 2 ≤ a) (hi : 0 < i) (he : e ≠ 0)
    (hp : p*e ≤ m) (hq : q*e ≤ n) (hk : k ≤ h*e)
    (pay : a^m*d^e*i^n < 2^k) :
    d ≤ (2^h-1)/(a^p*i^q) := by
  have pa : 0 < a := by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < a^p*i^q)).mpr
  apply Nat.le_sub_one_of_lt
  apply (Nat.pow_lt_pow_iff_left he).mp
  calc
    _ = a^(p*e)*d^e*i^(q*e) := by rw [pow_mul,pow_mul,mul_pow,mul_pow]; ac_rfl
    _ ≤ a^m*d^e*i^n := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pa hp)) (Nat.pow_le_pow_right hi hq)
    _ < 2^k := pay
    _ ≤ (2^h)^e := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) hk

theorem cap_square {A I r D K : ℕ} (ha : 2 ≤ A) (hi : 0 < I)
    (split : A^41 = r*D) (eq : K=A*r^2*I) (small : D*I^41 < 2^84)
    (save : K*(D*I^41)^5 < 2^434 ∨ (K*(D*I^41)^10 < 2^886 ∧ K < 2^186)) :
    D ≤ squareCap A I := by
  refine le_min ((Nat.le_div_iff_mul_le (Nat.pow_pos hi)).mpr (Nat.le_sub_one_of_lt small)) ?_
  rcases save with h|⟨h,b⟩
  · apply le_max_of_le_left
    apply root_cap (m:=83) (n:=206) (e:=3) (k:=434) ha hi
      (by decide) (by decide) (by decide) (by decide)
    rw [show A^83=A*(A^41)^2 by ring,split]
    rw [eq] at h
    convert h using 1
    ring
  · apply le_max_of_le_right
    rw [ite_eq_left (Nat.ble_eq.mpr (short_square split eq h b))]
    apply root_cap (m:=83) (n:=411) (e:=8) (k:=886) ha hi
      (by decide) (by decide) (by decide) (by decide)
    rw [show A^83=A*(A^41)^2 by ring,split]
    rw [eq] at h
    convert h using 1
    ring

theorem cap_cube {C J t E L : ℕ} (hc : 2 ≤ C) (hj : 0 < J)
    (split : C^41 = t*E) (eq : L=C^2*t^3*J) (small : E*J^20 < 2^64)
    (save : L*(E^2*J^41)^8 < 2^1045 ∨ (L*(E^2*J^41)^16 < 2^2135 ∧ L < 2^404)) :
    E ≤ cubeCap C J := by
  refine le_min ((Nat.le_div_iff_mul_le (Nat.pow_pos hj)).mpr (Nat.le_sub_one_of_lt small)) ?_
  rcases save with h|⟨h,b⟩
  · apply le_max_of_le_left
    apply root_cap (m:=125) (n:=329) (e:=13) (k:=1045) hc hj
      (by decide) (by decide) (by decide) (by decide)
    rw [show C^125=C^2*(C^41)^3 by ring,split]
    rw [eq] at h
    convert h using 1
    ring
  · apply le_max_of_le_right
    rw [ite_eq_left (Nat.ble_eq.mpr (short_cube split eq h b))]
    apply root_cap (m:=125) (n:=657) (e:=29) (k:=2135) hc hj
      (by decide) (by decide) (by decide) (by decide)
    rw [show C^125=C^2*(C^41)^3 by ring,split]
    rw [eq] at h
    convert h using 1
    ring

#print axioms cap_square
#print axioms cap_cube
end ErdosWoods.Three.Benelux.Next.Traversal
