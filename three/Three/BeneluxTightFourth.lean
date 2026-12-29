import Three.BeneluxTightLoss

/-!
# A square opposite a fourth power

Write X² = kY. For the shift d = ±1 or ±2 the remainder
of (X+d)⁴ modulo Y+d is
d²(k² + d² + 4dX − 6dk − 4kX). This cannot vanish, and
it gives a lower bound on kX. No factorization assumptions enter.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Tight

private theorem compare {a b l r z : ℕ}
    (da : z ∣ a) (db : z ∣ b) (h : a+l = b+r) (hl : l < z) (hr : r < z) : l = r := by
  have e := congrArg (· % z) h
  change (a+l)%z=(b+r)%z at e
  rwa [Nat.add_mod, Nat.add_mod b, Nat.dvd_iff_mod_eq_zero.mp da, Nat.dvd_iff_mod_eq_zero.mp db,
    zero_add,zero_add,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hr] at e

private theorem plus {x y k d : ℕ} (large : 100 ≤ x) (small : k < x)
    (pk : 0 < k) (pd : 0 < d) (le : d ≤ 2)
    (sq : x^2 = y*k) (cap : y+d ∣ (x+d)^4) : y ≤ 64*k*x := by
  by_contra! high
  have eq : ((x+d)^4 + (y+d)*(d*k^2)) + d^2*(6*d*k+4*k*x) =
      (y+d)*(y*k^2+4*d*x*k+6*d^2*k)+d^2*(k^2+d^2+4*d*x) := by
    have h : (x+d)^4 = (y*k)^2+4*d*x*(y*k)+6*d^2*(y*k)+4*d^3*x+d^4 := by
      rw [←sq]; ring
    rw [h]; ring
  have kp := Nat.mul_le_mul_left k large
  have kx := Nat.mul_le_mul_right x pk
  have xk := Nat.mul_le_mul_left k small.le
  have h1 : d^2*(6*d*k+4*k*x) < y+d := by
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> nlinarith only [kp,kx,large,high]
  have h2 : d^2*(k^2+d^2+4*d*x) < y+d := by
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> nlinarith only [xk,kx,large,high]
  have e := Nat.mul_left_cancel (Nat.pow_pos pd)
    (compare (dvd_add cap (dvd_mul_right _ _)) (dvd_mul_right _ _) eq h1 h2)
  by_cases h : k ≤ d
  · rcases (show k=1 ∧ d=1 ∨ k=1 ∧ d=2 ∨ k=2 ∧ d=2 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith only [e,large]
  · have h3 := Nat.mul_le_mul_right x (by omega : k+3*d ≤ 3*k)
    have h4 := Nat.mul_le_mul_right x (by omega : 1+d ≤ k)
    nlinarith only [e,xk,h3,h4,large,Nat.pow_le_pow_left le 2,Nat.zero_le (d*k)]

private theorem minus {x y k d a b : ℕ} (large : 100 ≤ x) (small : k < x)
    (pk : 0 < k) (pd : 0 < d) (le : d ≤ 2)
    (sq : x^2 = y*k) (cap : b ∣ a^4) (ex : a+d=x) (ey : b+d=y) :
    y ≤ 64*k*x := by
  by_contra! high
  have eq : (a^4 + b*(4*d*x*k)) + d^2*(4*k*x+4*d*x) =
      b*((y+d)*k^2+6*d^2*k)+d^2*(k^2+d^2+6*d*k) := by
    have h : a^4 + 4*d*x*(y*k) + 4*d^3*x = (y*k)^2+6*d^2*(y*k)+d^4 := by
      rw [←sq,←ex]; ring
    rw [←ey] at h ⊢
    nlinarith only [h]
  have kp := Nat.mul_le_mul_left k large
  have kx := Nat.mul_le_mul_right x pk
  have xk := Nat.mul_le_mul_left k small.le
  have h1 : d^2*(4*k*x+4*d*x) < b := by
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> nlinarith only [ey, kx,large,high]
  have h2 : d^2*(k^2+d^2+6*d*k) < b := by
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> nlinarith only [ey,xk,kp,kx,large,high]
  have e := Nat.mul_left_cancel (Nat.pow_pos pd)
    (compare (dvd_add cap (dvd_mul_right _ _)) (dvd_mul_right _ _) eq h1 h2)
  rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> nlinarith only [e,xk,kp,kx,large]

/-- A square cap and a fourth-power cap can be at any two distinct positions. -/
theorem square_fourth {x y i j : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^29 ≤ y)
    (hi : i < 3) (hj : j < 3) (ne : i ≠ j)
    (sq : y+i ∣ (x+i)^2) (quart : y+j ∣ (x+j)^4) :
    y^2 ≤ 2^7*x^3 := by
  have large : 100 ≤ x := by
    have h := Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x+i)) sq
    by_contra! l
    have := h.trans (Nat.pow_le_pow_left (by omega : x+i ≤ 101) 2)
    omega
  obtain ⟨k,hk⟩ := sq
  have pk := Nat.pos_of_dvd_of_pos (show k ∣ (x+i)^2 by rw [hk]; exact dvd_mul_left _ _)
    (Nat.pow_pos (by omega : 0 < x+i))
  have small : k < x+i := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < y+i)).mp
    rw [←hk, sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have bound : y+i ≤ 64*k*(x+i) := by
    rcases lt_or_gt_of_ne ne with t|t
    · rw [show x+j=x+i+(j-i) by omega,show y+j=y+i+(j-i) by omega] at quart
      exact plus (by omega) small pk (by omega) (by omega) hk quart
    · exact minus (d:=i-j) (by omega) small pk (by omega) (by omega) hk quart (by omega) (by omega)
  have h : y^2 ≤ 64*(x+i)^3 := by
    calc
      _ ≤ (y+i)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 64*k*(x+i)*(y+i) := by rw [sq]; exact Nat.mul_le_mul_right _ bound
      _ = 64*((y+i)*k)*(x+i) := by ring
      _ = _ := by rw [←hk]; ring
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^3)
  calc
    _ ≤ 5^3*(64*(x+i)^3) := Nat.mul_le_mul_left _ h
    _ = 64*(5*(x+i))^3 := by ring
    _ ≤ 64*(6*x)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 5^3*(2^7*x^3) := by rw [mul_pow, ←mul_assoc,←mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)

#print axioms square_fourth
end ErdosWoods.Three.Benelux.Tight
