import Three.Benelux
import Mathlib.Tactic.Ring

/-!
# Two square caps in a matching triple

For two positions at distance i, any factor m of the gap coprime to
both larger entries satisfies m² < i if both caps hold. Adjacent caps
are therefore incompatible. For the endpoints of a triple, a single
shared prime in the middle position is enough to exclude both caps.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

private theorem cap_gap {x y : ℕ} (lt : x < y) (cap : y ∣ x^2) :
    y ∣ (y-x)^2 := by
  let d := y-x
  have eq : d+x = y := Nat.sub_add_cancel lt.le
  have h : d^2 + y*(2*x) = y^2+x^2 := by rw [←eq]; ring
  apply (Nat.dvd_add_iff_left (dvd_mul_right y (2*x))).mpr
  rw [show (y-x)^2 + y*(2*x) = y^2+x^2 from h]
  exact dvd_add (dvd_pow_self _ (by decide)) cap

/-- A bound for all spacings, with no support assumptions. -/
theorem square_spacing {x y i m : ℕ} (lt : x < y) (hi : 0 < i)
    (left : y ∣ x^2) (right : y+i ∣ (x+i)^2)
    (gap : m ∣ y-x) (free : m.Coprime (y*(y+i))) : m^2 < i := by
  have low := cap_gap lt left
  have high : y+i ∣ (y-x)^2 := by
    simpa only [Nat.add_sub_add_right] using cap_gap (show x+i < y+i by omega) right
  have common : y.gcd (y+i) ∣ i := by
    rw [Nat.gcd_self_add_right]
    exact Nat.gcd_dvd_right _ _
  have prod : y*(y+i) ∣ i*(y-x)^2 := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul common (Nat.lcm_dvd low high)
  have pay := (free.pow_left 2).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd gap 2) i) prod
  have pos := Nat.pow_pos (Nat.sub_pos_of_lt lt) (n:=2)
  have small : (y-x)^2 < y*(y+i) := by
    rw [pow_two]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a:=y*(y+i))
  exact (Nat.le_of_dvd (Nat.mul_pos hi pos) pay).trans_lt (Nat.mul_lt_mul_of_pos_left small hi)

theorem square_adjacent {x y : ℕ} (lt : x < y) : ¬(y ∣ x^2 ∧ y+1 ∣ (x+1)^2) := by
  rintro ⟨l,r⟩
  exact (by decide : ¬(1:ℕ)^2 < 1)
    (square_spacing lt (by decide) l r (one_dvd _) (Nat.coprime_one_left _))

theorem square_endpoints {x y : ℕ} (lt : x < y)
    (middle : (y+1).primeFactors ⊆ (x+1).primeFactors) :
    ¬(y ∣ x^2 ∧ y+2 ∣ (x+2)^2) := by
  rintro ⟨l,r⟩
  obtain ⟨p,hp,py⟩ := Nat.exists_prime_and_dvd (show y+1 ≠ 1 by omega)
  have px := Nat.dvd_of_mem_primeFactors (middle (Nat.mem_primeFactors.mpr ⟨hp,py,by omega⟩))
  have gap : p ∣ y-x := by simpa using Nat.dvd_sub py px
  have cp : (y+1).Coprime (y*(y+2)) :=
    (show (y+1).Coprime y by simp).mul_right (show (y+1).Coprime (y+1+1) by simp)
  have bound := square_spacing lt (by decide) l r gap (cp.of_dvd_left py)
  exact (by decide : ¬(2:ℕ)^2 < 2) ((Nat.pow_le_pow_left hp.two_le 2).trans_lt bound)

/-- At most one entry of an equal-support triple admits a square cap. -/
theorem triple_square {x y : ℕ} (_hx : 0 < x) (lt : x < y)
    (_left : x.primeFactors = y.primeFactors)
    (middle : (x+1).primeFactors = (y+1).primeFactors)
    (_right : (x+2).primeFactors = (y+2).primeFactors) :
    ¬(y ∣ x^2 ∧ y+1 ∣ (x+1)^2) ∧
    ¬(y+1 ∣ (x+1)^2 ∧ y+2 ∣ (x+2)^2) ∧
    ¬(y ∣ x^2 ∧ y+2 ∣ (x+2)^2) :=
  ⟨square_adjacent lt, square_adjacent (Nat.add_lt_add_right lt 1),
    square_endpoints lt middle.symm.subset⟩

#print axioms triple_square
end ErdosWoods.Three.Benelux
