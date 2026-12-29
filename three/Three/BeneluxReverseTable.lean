import Three.Benelux
import Mathlib.Data.Nat.Sqrt

/-!
# A finite quadratic test for endpoint cofactors

Write A = u⁵e and M = 8 + ru². The mixed quadratic in the signed
endpoint has discriminant M (M + 16(A−1)(A−4)). For a perfect square
the two possible roots have absolute value less than 999.
The case M = 36, where the quadratic degenerates, is excluded separately.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

def delta (m a : ℤ) : ℤ := m*(m+16*(a-1)*(a-4))

def pass (m a : ℤ) : Prop :=
  m = 36 ∨ delta m a < 0 ∨ delta m a ≠ ((delta m a).natAbs.sqrt:ℤ)^2 ∨
  (3*m-24*(a+2)).natAbs + (delta m a).natAbs.sqrt < 2*(m-36).natAbs*999

instance (m a : ℤ) : Decidable (pass m a) := by unfold pass;infer_instance

private def row (u r : ℕ) :=
  (List.range (4*r^2)).all fun i =>
    if (i+1) ∣ 4*r^2 then decide (pass (8+r*u^2:ℕ) (u^5*(i+1):ℕ)) else true

private def rows (u : ℕ) :=
  (List.range 72).all fun i =>
    if (i+1)*u^2 ≤ 5*u^2+27*u+40 then row u (i+1) else true

set_option maxRecDepth 34000 in
set_option maxHeartbeats 0 in
private theorem checked : (List.range 80).all (fun i => rows (i+1)) = true := by decide +kernel

theorem table {u r e : ℕ} (hu : 0 < u) (bu : u ≤ 80) (hr : 0 < r)
    (bound : r*u^2 ≤ 5*u^2+27*u+40) (dvd : e ∣ 4*r^2) :
    pass (8+r*u^2:ℕ) (u^5*e:ℕ) := by
  have br : r ≤ 72 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hu (n:=2))
    have h := Nat.mul_le_mul_left u hu
    have h' : u ≤ u^2 := by simpa [sq] using h
    omega
  have he := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pow_pos hr)) dvd
  have ep := Nat.pos_of_dvd_of_pos dvd (Nat.mul_pos (by decide) (Nat.pow_pos hr))
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have z := List.all_eq_true.mp checked u (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp z r (List.mem_range.mpr (by omega))
  simp [bound] at t
  have w := List.all_eq_true.mp t e (List.mem_range.mpr he)
  simp [dvd] at w
  exact w

#print axioms table
end ErdosWoods.Three.Benelux.Reverse.Edge
