import Three.Benelux

/-!
# Simultaneous gcd bound for three positions

The central gcd is coprime to both endpoint gcds. The common divisor
of the two endpoint gcds divides 2, and can only be 2 for even y.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

/-- All three gcds can be charged to the same gap, with at most one
extra factor of two for the two endpoints. -/
theorem triple_product_dvd (x y : ℕ) :
    x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) ∣
      (if 2 ∣ y then 2 else 1) * (y-x) := by
  let a := x.gcd y
  let b := (x+1).gcd (y+1)
  let c := (x+2).gcd (y+2)
  have gap (i : ℕ) : (x+i).gcd (y+i) ∣ y-x := by
    simpa only [Nat.add_sub_add_right] using
      Nat.dvd_sub (Nat.gcd_dvd_right (x+i) (y+i)) (Nat.gcd_dvd_left _ _)
  have ay : a ∣ y := Nat.gcd_dvd_right _ _
  have by' : b ∣ y+1 := Nat.gcd_dvd_right _ _
  have cy : c ∣ y+2 := Nat.gcd_dvd_right _ _
  have shared : a.gcd c ∣ if 2 ∣ y then 2 else 1 := by
    have d₀ := (Nat.gcd_dvd_left a c).trans ay
    have d₂ := (Nat.gcd_dvd_right a c).trans cy
    have d : a.gcd c ∣ 2 := by simpa using Nat.dvd_sub d₂ d₀
    split
    · exact d
    · rename_i odd
      have e := (Nat.prime_two.eq_one_or_self_of_dvd _ d).resolve_right
        (fun h => odd (h ▸ d₀))
      rw [e]
  have ab := Nat.Coprime.of_dvd ay by' (show y.Coprime (y+1) by simp)
  have cb := Nat.Coprime.of_dvd cy by' (show (y+2).Coprime (y+1) by
    rw [Nat.coprime_comm]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  have cop : (a.lcm c).Coprime b :=
    (ab.mul_left cb).of_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have total := cop.mul_dvd_of_dvd_of_dvd (Nat.lcm_dvd (gap 0) (gap 2)) (gap 1)
  change a*b*c ∣ _
  rw [mul_right_comm,← Nat.gcd_mul_lcm a c, mul_assoc]
  exact mul_dvd_mul shared total

/-- Strict version obtained by comparing the positive gap with y. -/
theorem triple_product {x y : ℕ} (hx : 0 < x) (lt : x < y) :
    x.gcd y * (x+1).gcd (y+1) * (x+2).gcd (y+2) < (if 2 ∣ y then 2 else 1) * y := by
  have p : 0 < (if 2 ∣ y then 2 else 1 : ℕ) := by split <;> decide
  exact (Nat.le_of_dvd (Nat.mul_pos p (Nat.sub_pos_of_lt lt)) (triple_product_dvd x y)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (by omega) p)

#print axioms triple_product
end ErdosWoods.Three.Benelux
