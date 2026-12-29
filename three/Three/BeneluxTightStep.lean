import Three.BeneluxSquareCube

/-!
# A square and a cube in any two positions

The endpoints are allowed. For distance two, the remainder after removing
the integral main term of the cube is divisible by both the cube divisor
and the square-column gcd. The potential common factor costs at most two.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Tight

private theorem step {x y z k N : ℕ} (pos : 0 < x)
    (sq : x^2 = y*k) (hz : 0 < z)
    (away : (Nat.gcd x y).gcd z ∣ 2)
    (dg : Nat.gcd x y ∣ N) (dz : z ∣ 2*N)
    (pn : 0 < N) (upper : N ≤ 6*k*z) :
    y^3 ≤ 576*x^4 := by
  have both : Nat.gcd x y * z ∣ 2*(2*N) := by
    rw [← Nat.gcd_mul_lcm]
    exact mul_dvd_mul away (Nat.lcm_dvd (dvd_mul_of_dvd_right dg _) dz)
  have small : Nat.gcd x y ≤ 24*k := by
    apply Nat.le_of_mul_le_mul_right _ hz
    nlinarith only [Nat.le_of_dvd (by omega : 0 < 2*(2*N)) both,upper]
  have pay : y ∣ (Nat.gcd x y)^2 := by
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq]; exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  have bound := (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_left y pos)) pay).trans
    (Nat.pow_le_pow_left small 2)
  calc
    y^3 = y * y^2 := by ring
    _ ≤ (24*k)^2*y^2 := Nat.mul_le_mul_right _ bound
    _ = 576*(y*k)^2 := by ring
    _ = 576*x^4 := by rw [←sq]; ring

private theorem outer {x y a b : ℕ} (pos : 0 < x) (high : 1000 ≤ y)
    (sq : y ∣ x^2) (cube : b ∣ a^3)
    (sep : x+2=a ∧ y+2=b ∨ a+2=x ∧ b+2=y) :
    y^3 ≤ 1000*x^4 := by
  by_cases close : y ≤ 10*x
  · calc
      y^3 ≤ (10*x)^3 := Nat.pow_le_pow_left close _
      _ = 1000*x^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide))
  obtain ⟨k,hk⟩ := sq
  have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ x^2 by rw [hk]; exact dvd_mul_left _ _)
    (Nat.pow_pos pos)
  have kx := Nat.mul_le_mul_left k (by omega : 10*x ≤ y)
  have ky := Nat.mul_le_mul_right y kp
  have gy := Nat.gcd_dvd_right x y
  have gx := Nat.gcd_dvd_left x y
  refine le_trans ?_ (Nat.mul_le_mul_right (x^4) (by decide : 576 ≤ 1000))
  rcases sep with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let N := 3*k*y+6*x - (2*y+k*x)
    have h : 2*y+k*x < 3*k*y+6*x := by nlinarith only [kx,ky,pos]
    have eq : N + (2*y+k*x) = 3*k*y + 6*x := Nat.sub_add_cancel h.le
    have e : 2*N + (y+2)*(k*x+4) = (x+2)^3 := by
      nlinarith only [eq,hk,congrArg (· * x) hk]
    apply step pos hk (Nat.succ_pos (y+1)) _ _ _ (Nat.sub_pos_of_lt h)
    · nlinarith only [eq, Nat.zero_le (k*x), Nat.zero_le k, close, ky]
    · have d := Nat.gcd_dvd_right (Nat.gcd x y) (y+2)
      simpa using Nat.dvd_sub d ((Nat.gcd_dvd_left _ _).trans gy)
    · exact Nat.dvd_sub (dvd_add (dvd_mul_of_dvd_right gy _) (dvd_mul_of_dvd_right gx _))
        (dvd_add (dvd_mul_of_dvd_right gy _) (dvd_mul_of_dvd_right gx _))
    · exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr (e.symm ▸ cube)
  · let N := (3*k+2)*(b+2) - (k+6)*(a+2)
    have h : (k+6)*(a+2) < (3*k+2)*(b+2) := by nlinarith only [kx,ky,pos,close]
    have eq : N + (k+6)*(a+2) = (3*k+2)*(b+2) := Nat.sub_add_cancel h.le
    have e : 2*N + a^3 = b*(k*(a+2)+4) := by
      nlinarith only [eq,hk,congrArg (· * (a+2)) hk]
    apply step pos hk (show 0 < b by omega) _ _ _ (Nat.sub_pos_of_lt h)
    · nlinarith only [eq,ky, Nat.mul_le_mul_left k high, Nat.zero_le (k*(a+2)), pos]
    · simpa using Nat.dvd_sub ((Nat.gcd_dvd_left _ b).trans gy) (Nat.gcd_dvd_right _ b)
    · exact Nat.dvd_sub (dvd_mul_of_dvd_right gy _) (dvd_mul_of_dvd_right gx _)
    · exact (Nat.dvd_add_iff_left cube).mpr (e.symm ▸ dvd_mul_right _ _)

/-- A square cap and a cube cap at any distinct positions in a triple. -/
theorem square_cube {x y i j : ℕ} (hx : 0 < x) (lt : x < y) (high : 1000 ≤ y)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) :
    y^3 ≤ 2^12*x^4 := by
  have a : 6 ≤ x := by
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    by_contra! l
    have := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 7) 2)
    omega
  have bound : (y+i)^3 ≤ 1000*(x+i)^4 := by
    rcases (show j=i+1 ∨ i=j+1 ∨ i+2=j ∨ j+2=i by omega) with rfl|rfl|rest
    · rw [←add_assoc,←add_assoc] at cube
      have h := (SquareCube.first (by omega) (by omega) (by omega) sq cube).2
      exact h.le.trans (Nat.mul_le_mul_right _ (by decide))
    · rw [←add_assoc,←add_assoc] at sq ⊢
      have h := (SquareCube.second (by omega) (by omega) cube sq).2
      exact h.le.trans (Nat.mul_le_mul_right _ (by decide))
    · exact outer (by omega) (by omega) sq cube (by omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^4)
  calc
    3^4*y^3 ≤ 3^4*((y+i)^3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 3^4*(1000*(x+i)^4) := Nat.mul_le_mul_left _ bound
    _ = 1000*(3*(x+i))^4 := by rw [mul_pow]; ring
    _ ≤ 1000*(4*x)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 3^4*(2^12*x^4) := by rw [mul_pow,←mul_assoc,←mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

#print axioms square_cube
end ErdosWoods.Three.Benelux.Tight
