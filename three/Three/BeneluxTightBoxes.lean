import Three.BeneluxTightForm

/-!
# Finite ranges for the square and cube parameters

The identity A^(41e−1) I = K D^e bounds A from above using only the
upper bounds for the quotient K and residual factor D.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048
namespace ErdosWoods.Three.Benelux.Tight

variable {X Y e A r D I : ℕ}

theorem Form.square (f : Form X Y 2 A r D I) (hy : 0 < Y)
    (cost : X^2 < 2^300*Y) :
    A ≤ 52 ∧ D ≤ 2^81 ∧ I ≤ 4 ∧ A*r^2*I < 2^300 := by
  have h : D*I^40 < 2^81 := by simpa only [show 2-1=1 from rfl,pow_one] using f.residual
  have d : D ≤ 2^81 := (Nat.le_mul_of_pos_right D (Nat.pow_pos f.pi)).trans h.le
  have i : I ≤ 4 := by
    by_contra! l
    exact h.not_ge (((by decide : 2^81 ≤ 5^40).trans (Nat.pow_le_pow_left l _)).trans
      (Nat.le_mul_of_pos_left _ f.pd))
  have k : A*r^2*I < 2^300 := by
    apply (Nat.mul_lt_mul_left hy).mp
    have eq : X^2 = Y*(A*r^2*I) := by simpa only [show 2-1=1 from rfl,pow_one] using f.quotient
    rw [←eq,mul_comm Y]; exact cost
  refine ⟨?_,d,i,k⟩
  by_contra! bad
  have big : 53^81 ≤ 2^300*(2^81)^2 := by
    calc
      _ ≤ A^81 := Nat.pow_le_pow_left bad _
      _ ≤ A^81*I := Nat.le_mul_of_pos_right _ f.pi
      _ = (A*r^2*I)*D^2 := by
        rw [show A^81=A*(A^40)^2 by ring, f.split]; ring
      _ ≤ _ := Nat.mul_le_mul k.le (Nat.pow_le_pow_left d _)
  exact (by decide : ¬ 53^81 ≤ 2^300*(2^81)^2) big

theorem Form.cube (f : Form X Y 3 A r D I) (hy : 0 < Y)
    (cost : X^3 < 2^695*Y) :
    A ≤ 146 ∧ D ≤ 2^61 ∧ I ≤ 8 ∧ A^2*r^3*I < 2^695 := by
  have h : D^2*I^40 < 2^122 := f.residual
  have d : D ≤ 2^61 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos f.pi)).trans h.le
  have i : I ≤ 8 := by
    by_contra! l
    exact h.not_ge (((by decide : 2^122 ≤ 9^40).trans (Nat.pow_le_pow_left l _)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos f.pd)))
  have k : A^2*r^3*I < 2^695 := by
    apply (Nat.mul_lt_mul_left hy).mp
    have eq : X^3 = Y*(A^2*r^3*I) := f.quotient
    rw [←eq,mul_comm Y]; exact cost
  refine ⟨?_,d,i,k⟩
  by_contra! bad
  have big : 147^122 ≤ 2^695*(2^61)^3 := by
    calc
      _ ≤ A^122 := Nat.pow_le_pow_left bad _
      _ ≤ A^122*I := Nat.le_mul_of_pos_right _ f.pi
      _ = (A^2*r^3*I)*D^3 := by
        rw [show A^122=A^2*(A^40)^3 by ring, f.split]; ring
      _ ≤ _ := Nat.mul_le_mul k.le (Nat.pow_le_pow_left d _)
  exact (by decide : ¬ 147^122 ≤ 2^695*(2^61)^3) big

private theorem payment {x y n K : ℕ} (_hx : 0 < x) (high : 2^87 ≤ y)
    (hn : n < 3) (low : y^4 ≤ 2^7*x^5) (eq : (x+n)^e = (y+n)*K)
    (le : 2 ≤ e) :
    (2^87)^(4*e-5) ≤ 2^(7*e+5)*K^5 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < y^5)
  calc
    _ ≤ y^5*y^(4*e-5) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = (y^4)^e := by rw [←pow_add,Nat.add_sub_of_le (by omega),pow_mul]
    _ ≤ (2^7*x^5)^e := Nat.pow_le_pow_left low _
    _ ≤ (2^7*(x+n)^5)^e := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _
    _ = (2^7)^e*((y+n)*K)^5 := by rw [mul_pow,←eq,Nat.pow_right_comm (x+n)]
    _ ≤ (2^7)^e*((2*y)*K)^5 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
    _ = _ := by rw [mul_pow,mul_pow,←pow_mul,pow_add]; ring

theorem low_square {x y n K : ℕ} (hx : 0 < x) (high : 2^87 ≤ y)
    (hn : n < 3) (low : y^4 ≤ 2^7*x^5) (eq : (x+n)^2 = (y+n)*K) : 2^47 ≤ K := by
  have h := payment hx high hn low eq (by decide)
  by_contra! l
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 5))
  revert b
  decide

theorem low_cube {x y n K : ℕ} (hx : 0 < x) (high : 2^87 ≤ y)
    (hn : n < 3) (low : y^4 ≤ 2^7*x^5) (eq : (x+n)^3 = (y+n)*K) : 2^114 ≤ K := by
  have h := payment hx high hn low eq (by decide)
  by_contra! l
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l.le 5))
  revert b
  decide

#print axioms Form.square
#print axioms Form.cube
#print axioms low_square
#print axioms low_cube
end ErdosWoods.Three.Benelux.Tight
