import Three.BeneluxGap

/-!
# A lower bound on the multipliers in quadratic divisibility

No prime support hypotheses are needed for the determinant estimate.
If b divides h a² and b+1 divides h (a+1)², replace a and a+1 with
the corresponding gcds and multiply using coprimality. The resulting
multiple is large enough to bound the square of the reduced gap by h.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem pay {a b h k : ℕ} (hk : 0 < k) (d : b ∣ h * a^k) :
    b ∣ h * (Nat.gcd a b)^k := by
  rw [← Nat.pow_gcd_pow, ← Nat.gcd_mul_left]
  exact Nat.dvd_gcd d (dvd_mul_of_dvd_right (dvd_pow_self b hk.ne') h)

/-- A simultaneous quadratic multiplier bounds the square of the
entire reduced gap, including prime powers. -/
theorem multiplier_gap {a b h : ℕ} (lt : a < b) (hh : 0 < h)
    (first : b ∣ h*a^2) (second : b+1 ∣ h*(a+1)^2) :
    let D := (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1))
    b*(b+1)*D^2 ≤ h*(b-a)^2 ∧ D^2 < h := by
  let u := Nat.gcd a b
  let v := Nat.gcd (a+1) (b+1)
  let D := (b-a)/(u*v)
  have hb : 0 < b := by omega
  have gap : u*v ∣ b-a := (dvd_mul_right _ _).trans (gap_dvd a b)
  have pv := Nat.pos_of_dvd_of_pos gap (Nat.sub_pos_of_lt lt)
  have eq : u*v*D = b-a := Nat.mul_div_cancel' gap
  have dv : b*(b+1) ∣ h*(u*v)^2 := by
    rw [mul_pow]
    apply (show b.Coprime (b+1) by simp).mul_dvd_of_dvd_of_dvd
    · rw [← mul_assoc]
      exact dvd_mul_of_dvd_left (pay (by decide) first) _
    · rw [mul_comm (u^2), ← mul_assoc]
      exact dvd_mul_of_dvd_left (pay (by decide) second) _
  have main : b*(b+1)*D^2 ≤ h*(b-a)^2 := by
    calc b*(b+1)*D^2 ≤ h*(u*v)^2*D^2 :=
           Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos hh (Nat.pow_pos pv)) dv)
         _ = h*(b-a)^2 := by rw [mul_assoc, ← mul_pow, eq]
  refine ⟨main, Nat.lt_of_mul_lt_mul_left (a:=b*(b+1)) (main.trans_lt ?_)⟩
  rw [mul_comm h]
  apply Nat.mul_lt_mul_of_pos_right _ hh
  exact (Nat.pow_le_pow_left (Nat.sub_le b a) 2).trans_lt
    (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hb)

/-- The square of the smallest odd radical is already a sufficient
multiplier in this criterion. -/
theorem quadratic_bound {a b h : ℕ} (lt : a < b) (hh : 0 < h)
    (first : b ∣ h*a^2) (second : b+1 ∣ h*(a+1)^2)
    (small : h ≤ (min (oddRad b) (oddRad (b+1)))^2) :
    fresh a b < min (oddRad b) (oddRad (b+1)) :=
  (fresh_le_gap lt).trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((multiplier_gap lt hh first second).2.trans_le small))

private theorem pay_extra {a b k : ℕ} (dv : b ∣ a^(k+2)) :
    b ∣ (Nat.gcd a b)^k*a^2 := by
  have h := pay (by omega : 0 < k+2) (show b ∣ 1*a^(k+2) by simpa)
  rw [one_mul,pow_add] at h
  exact h.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) _))

/-- The strict cost of the two exponents in excess of two.
In particular one quadratic and one cubic cap force the square of the
reduced gap to be smaller than the gcd in the cubic column. -/
theorem power_gap {a b i j : ℕ} (lt : a < b) (first : b ∣ a^(i+2))
    (second : b+1 ∣ (a+1)^(j+2)) :
    ((b-a)/(Nat.gcd a b * Nat.gcd (a+1) (b+1)))^2 <
      (Nat.gcd a b)^i * (Nat.gcd (a+1) (b+1))^j := by
  apply (multiplier_gap lt (Nat.mul_pos
    (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ (by omega)))
    (Nat.pow_pos (Nat.gcd_pos_of_pos_right _ (by omega)))) ?_ ?_).2
  · rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (pay_extra first) _
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right (pay_extra second) _

#print axioms multiplier_gap
#print axioms quadratic_bound
#print axioms power_gap
end ErdosWoods.Three.Benelux
