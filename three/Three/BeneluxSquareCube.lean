import Three.BeneluxMultiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One square cap and one cube cap

Let X,Y be the entries of the square column and let k = X²/Y. With
the neighbouring entries subject to the cubic divisibility, a positive multiple of gcd(X,Y)
can be bounded by 3k in either orientation. Since Y divides gcd(X,Y)²,
this implies Y³ ≤ 9X⁴. We also exclude equality for Y ≥ 32.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux
namespace SquareCube

private theorem estimate {x y z k N : ℕ} (lt : x < y) (high : 32 ≤ y)
    (sq : x^2 = y*k) (hk : 0 < k) (near : y ≤ z+1)
    (cop : y.Coprime z) (div : z ∣ N)
    (eq : N + y + k*x = 3*(k*y+x)) :
    Nat.gcd x y < 3*k ∧ y^3 < 9*x^4 := by
  have pos : 0 < N := by
    nlinarith only [eq, Nat.mul_le_mul_right y hk, Nat.mul_le_mul_left k lt.le, high]
  have room : 3*x+3*k < y + k*x := by
    by_cases h : 3 ≤ k
    · have hx : 3 ≤ x := by nlinarith only [sq,high, Nat.mul_le_mul_left y h]
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [high,Nat.mul_le_mul_left d hx]
    · have hx : 5 ≤ x := by nlinarith only [sq,high,Nat.mul_le_mul_left y hk]
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;> nlinarith only [sq,hx,high]
  have upper : N < 3*k*z := by
    nlinarith only [Nat.mul_le_mul_left k near, eq, room]
  have g : Nat.gcd x y ∣ N := by
    have gx := Nat.gcd_dvd_left x y
    have gy := Nat.gcd_dvd_right x y
    apply (Nat.dvd_add_iff_left gy).mpr
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right gx k)).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right gy k) gx) _
  have gd := (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x y) cop).mul_dvd_of_dvd_of_dvd g div
  have small : Nat.gcd x y < 3*k :=
    Nat.lt_of_mul_lt_mul_right ((Nat.le_of_dvd pos gd).trans_lt upper)
  have dp : y ∣ (Nat.gcd x y)^2 := by
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq];exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  have hs := (Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right x (by omega : 0 < y))) dp).trans_lt
    (Nat.pow_lt_pow_left small (by decide : 2 ≠ 0))
  refine ⟨small, ?_⟩
  calc y^3 = y*y^2 := by ring
       _ < (3*k)^2*y^2 := Nat.mul_lt_mul_of_pos_right hs (by positivity)
       _ = 9*(y*k)^2 := by ring
       _ = 9*x^4 := by rw [← sq]; ring

/-- The square divisibility is in the first position. -/
theorem first {a b : ℕ} (ha : 0 < a) (lt : a < b) (high : 32 ≤ b)
    (left : b ∣ a^2) (right : b+1 ∣ (a+1)^3) :
    Nat.gcd a b < 3*(a^2/b) ∧ b^3 < 9*a^4 := by
  let k := a^2/b
  have sq : a^2 = b*k := (Nat.mul_div_cancel' left).symm
  have hk := Nat.pos_of_dvd_of_pos (show k ∣ a^2 by rw [sq];exact dvd_mul_left _ _) (Nat.pow_pos ha)
  have non : b + k*a ≤ 3*(k*b+a) := by
    nlinarith only [Nat.mul_le_mul_left k lt.le, Nat.mul_le_mul_right b hk]
  let N := 3*(k*b+a) - (b+k*a)
  have eq : N + b + k*a = 3*(k*b+a) := by rw [add_assoc];exact Nat.sub_add_cancel non
  have h : N + (b+1)*(k*a+1) = (a+1)^3 := by
    nlinarith only [sq, eq, congrArg (· * a) sq]
  have dv : b+1 ∣ N := (Nat.dvd_add_iff_left (dvd_mul_right _ (k*a+1))).mpr (h.symm ▸ right)
  exact estimate lt high sq hk (by omega) (by simp) dv eq

/-- The square divisibility is in the second position. Here the integer
multiple of the gcd is kX + 1 − (X−1)³/(Y−1). -/
private theorem reverse_estimate {x y z k N : ℕ} (lt : x < y) (high : 32 ≤ y)
    (sq : x^2 = y*k) (hk : 0 < k) (near : z+1 = y)
    (cop : y.Coprime z) (div : z ∣ N)
    (eq : N + (k+3)*x = (3*k+1)*y) :
    Nat.gcd x y ≤ 3*k ∧ y^3 < 9*x^4 := by
  have hx : 5 < x := by nlinarith only [sq,high,Nat.mul_le_mul_left y hk]
  have pos : 0 < N := by
    nlinarith only [eq, sq, Nat.mul_le_mul_left k lt.le, hx, lt]
  have upper : N < (3*k+1)*z := by
    rw [← near] at eq
    nlinarith only [eq,hx,Nat.mul_le_mul_left k hx]
  let g := Nat.gcd x y
  have gN : g ∣ N := by
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (show g ∣ x from Nat.gcd_dvd_left x y) (k+3))).mpr
    rw [eq]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have gd : g*z ∣ N :=
    (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x y) cop).mul_dvd_of_dvd_of_dvd gN div
  have bound := Nat.le_of_dvd pos gd
  have small : g ≤ 3*k := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (bound.trans_lt upper))
  have dp : y ∣ g^2 := by
    unfold g
    rw [← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (by rw [sq];exact dvd_mul_right _ _) (dvd_pow_self _ (by decide))
  have low : y ≤ g^2 := Nat.le_of_dvd (Nat.pow_pos (Nat.gcd_pos_of_pos_right x (by omega : 0 < y))) dp
  have hs : y < (3*k)^2 := by
    by_contra! h
    have gy : g = 3*k := le_antisymm small (le_of_not_gt fun l =>
      h.not_gt (low.trans_lt (Nat.pow_lt_pow_left l (by decide))))
    have yv : y = 9*k^2 := by
      rw [gy] at low
      nlinarith only [low,h]
    obtain ⟨w,hw⟩ := div
    have we : w = 3*k := by
      rw [hw,mul_comm z] at upper bound
      rw [gy] at bound
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right upper))
        (Nat.le_of_mul_le_mul_right bound (by omega))
    have eq' : (k+3)*x = y+3*k := by
      rw [hw,we,← near] at eq
      nlinarith only [eq,near]
    have eq'' := congrArg (fun a : ℕ => a^2) eq'
    change ((k+3)*x)^2 = (y+3*k)^2 at eq''
    rw [mul_pow,sq,yv] at eq''
    have more : 1 < k := by
      by_contra! no
      rw [show k = 1 by omega] at yv
      omega
    obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k from more)
    rw [ed] at eq''
    nlinarith only [eq'', Nat.zero_le d, Nat.zero_le (d^2), Nat.zero_le (d^3),
      Nat.zero_le (d^4), Nat.zero_le (d^5)]
  refine ⟨small, ?_⟩
  calc y^3 = y*y^2 := by ring
       _ < (3*k)^2*y^2 := Nat.mul_lt_mul_of_pos_right hs (by positivity)
       _ = 9*(y*k)^2 := by ring
       _ = 9*x^4 := by rw [← sq]; ring

theorem second {a b : ℕ} (lt : a < b) (high : 32 ≤ b+1)
    (left : b ∣ a^3) (right : b+1 ∣ (a+1)^2) :
    Nat.gcd (a+1) (b+1) ≤ 3*((a+1)^2/(b+1)) ∧ (b+1)^3 < 9*(a+1)^4 := by
  let k := (a+1)^2/(b+1)
  have sq : (a+1)^2 = (b+1)*k := (Nat.mul_div_cancel' right).symm
  have hk := Nat.pos_of_dvd_of_pos (show k ∣ (a+1)^2 by rw [sq];exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.succ_pos _))
  have hx : 5 < a+1 := by nlinarith only [sq,high,Nat.mul_le_mul_left (b+1) hk]
  have non : (k+3)*(a+1) ≤ (3*k+1)*(b+1) := by
    nlinarith only [sq,hx,Nat.mul_le_mul_left k (Nat.succ_le_succ lt.le)]
  let N := (3*k+1)*(b+1) - (k+3)*(a+1)
  have eq : N + (k+3)*(a+1) = (3*k+1)*(b+1) := Nat.sub_add_cancel non
  have h : N + a^3 = b*(k*(a+1)+1) := by
    nlinarith only [sq, eq, congrArg (· * a) sq]
  have dv : b ∣ N := (Nat.dvd_add_iff_left left).mpr (h.symm ▸ dvd_mul_right _ _)
  exact reverse_estimate (Nat.succ_lt_succ lt) high sq hk rfl (by simp) dv eq

#print axioms first
#print axioms second
end SquareCube
end ErdosWoods.Three.Benelux
