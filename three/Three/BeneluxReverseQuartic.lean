import Three.BeneluxReverseJoint
import Three.BeneluxReversePin

/-!
# The mixed cubic and quartic obstruction

Two reverse squares, with a forward cube at one and a forward fourth
at the other, force the square of the remaining gcd below twice the
smaller start. No prime support assumption is needed in this statement.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse

private theorem arranged_product {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (o : Arrangement i j k) :
    (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y := by
  have h := product hx lt
  rcases o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simpa only [Nat.add_zero,mul_assoc,mul_left_comm,mul_comm] using h

private theorem contradict {x y i j a b : ℕ}
    (back : x+i ∣ (y+i)^2) (back' : x+j ∣ (y+j)^2)
    (ea : (x+i)^3 = (y+i)*a) (eb : (x+j)^4 = (y+j)*b)
    (hx : 0 < x) (ha : 686 < a) (hb : 1000000 ≤ b)
    (pin : ((j-i:ℤ)*defect x i j a b + 3*(j-i:ℤ)^4).natAbs = 6 ∨
      ((j-i:ℤ) = -2 ∧ defect x i j a b = 6)) : False := by
  have dv := Int.natAbs_dvd_natAbs.mpr (at_second (b:=b) (j:=j) ea)
  rw [Int.natAbs_natCast] at dv
  have db : b ∣ ((j-i:ℤ)*defect x i j a b + 3*(j-i:ℤ)^4).natAbs^7 :=
    (cofactor (by omega) back' (by decide) eb).trans (pow_dvd_pow_of_dvd dv 7)
  rcases pin with small | ⟨gap,six⟩
  · rw [small] at db
    have := Nat.le_of_dvd (by decide : 0 < 6^7) db
    omega
  have dv' := Int.natAbs_dvd_natAbs.mpr (at_first (a:=a) (i:=i) eb)
  rw [Int.natAbs_natCast,gap,six] at dv'
  rw [gap,six] at db
  norm_num at db dv'
  have da : a ∣ 28^5 := (cofactor (by omega) back (by decide) ea).trans
    (pow_dvd_pow_of_dvd dv' 5)
  have sub : a ∣ b-6 := by
    rw [←Int.ofNat_dvd, Nat.cast_sub (show 6 ≤ b by omega)]
    refine ⟨(x:ℤ)+i+4*(j-i:ℤ),?_⟩
    unfold defect at six
    push_cast
    linear_combination six
  exact ha.not_ge (cofactor_table da db hb sub)

/-- The mixed obstruction, with only the two reverse bounds and the
forward cubic and quartic bounds on the specified columns. -/
theorem fourth_gcd {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 1000000000 ≤ y)
    (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (back : x+i ∣ (y+i)^2) (back' : x+j ∣ (y+j)^2)
    (cube : y+i ∣ (x+i)^3) (fourth : y+j ∣ (x+j)^4) :
    ((x+k).gcd (y+k))^2 < 2*x := by
  by_contra! cost
  have large : 512 ≤ x := by
    by_contra! small
    have row := (Nat.le_of_dvd (Nat.pow_pos (show 0 < x+i by omega)) cube).trans
      (Nat.pow_le_pow_left (show x+i ≤ 513 by omega) 3)
    omega
  have o := arrange hi hj hk ij jk ik
  have pa := Nat.gcd_pos_of_pos_left (y+i) (show 0 < x+i by omega)
  have pb := Nat.gcd_pos_of_pos_left (y+j) (show 0 < x+j by omega)
  have da := bidirectional (by omega) back (by decide : 1 ≤ 3) (by simpa using cube)
  have db := bidirectional (by omega) back' (by decide : 1 ≤ 4) (by simpa using fourth)
  have first : x^2*y ≤ ((x+i).gcd (y+i))^5 := by
    rw [pow_one] at da
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right x i) 2)
      (Nat.le_add_right y i)).trans (Nat.le_of_dvd (Nat.pow_pos pa) da)
  have second : x^3*y ≤ ((x+j).gcd (y+j))^7 := by
    rw [pow_one] at db
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right x j) 3)
      (Nat.le_add_right y j)).trans (Nat.le_of_dvd (Nat.pow_pos pb) db)
  have quad := quadratic hx (joint_height (arranged_product hx lt o) first second cost)
  obtain ⟨a,ea⟩ := cube
  obtain ⟨b,eb⟩ := fourth
  obtain ⟨low,pin⟩ := fixed_defect o hi hj ij large high quad ea eb
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) cost
  obtain ⟨ha,hb⟩ := cofactor_floor hi hj high low ea eb
  exact contradict back back' ea eb hx ha hb pin

#print axioms fourth_gcd
end ErdosWoods.Three.Benelux.Reverse
