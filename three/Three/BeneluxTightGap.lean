import Three.BeneluxTightSharp
import Three.BeneluxTightLoss
import Three.BeneluxJointSum

/-!
# Residuals in the exact-gap case

With a common reverse cap 41 and forward caps 2,3,7, the product of the
three gcds needs the whole endpoint overlap. Even if this overlap is
available, each joint divisor must exhaust its gcd to within a factor
strictly smaller than two after taking the appropriate root.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 8192
namespace ErdosWoods.Three.Benelux.Tight

/-- The integer quotient left over after charging both directions. -/
def Residual (X Y e : ℕ) : Prop :=
  ∃ R : ℕ, R < 2^(e*41-1) ∧
    (X.gcd Y)^(e*41-1) = X^(e-1)*Y^40*R

private theorem reject {y g f r A B C s t u : ℕ} (py : 0 < y)
    (a : 0 < A) (b : 0 < B) (c : 0 < C)
    (left : 2^A*y^s ≤ g^A) (mid : y^t ≤ f^B) (right : y^u ≤ r^C)
    (total : g*f*r < 2*y)
    (enough : A*B*C ≤ s*(B*C)+t*(A*C)+u*(A*B)) : False := by
  apply (Nat.pow_lt_pow_left total (Nat.mul_pos (Nat.mul_pos a b) c).ne').not_ge
  calc
    _ = 2^(A*B*C)*y^(A*B*C) := mul_pow _ _ _
    _ ≤ 2^(A*B*C)*y^(s*(B*C)+t*(A*C)+u*(A*B)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right py enough)
    _ = (2^A*y^s)^(B*C)*(y^t)^(A*C)*(y^u)^(A*B) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←mul_assoc A,pow_add,pow_add]; ac_rfl
    _ ≤ (g^A)^(B*C)*(f^B)^(A*C)*(r^C)^(A*B) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left left _) (Nat.pow_le_pow_left mid _))
        (Nat.pow_le_pow_left right _)
    _ = _ := by
      rw [←pow_mul,←pow_mul,←pow_mul,←mul_assoc A,show B*(A*C) = A*B*C by ring,
        mul_comm C (A*B),mul_pow,mul_pow]

private theorem one {x y i j k e f h m n : ℕ}
    (hx : 0 < x) (lt : x < y) (pe : 0 < e)
    (pe' : 0 < 435*(e*41-1)) (pf : 0 < 435*(f*41-1)) (ph : 0 < 435*(h*41-1))
    (low : y^341 ≤ x^435)
    (small : (x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k) < 2*y)
    (forward : y+i ∣ (x+i)^e) (back : x+i ∣ (y+i)^41)
    (mid : y^m ≤ ((x+j).gcd (y+j))^(435*(f*41-1)))
    (right : y^n ≤ ((x+k).gcd (y+k))^(435*(h*41-1)))
    (enough : 435*(e*41-1)*(435*(f*41-1))*(435*(h*41-1)) ≤
      (341*(e-1)+435*40)*(435*(f*41-1)*(435*(h*41-1))) +
      m*(435*(e*41-1)*(435*(h*41-1))) + n*(435*(e*41-1)*(435*(f*41-1)))) :
    Residual (x+i) (y+i) e := by
  obtain ⟨R,eq⟩ := joint_power pe (by decide : 0 < 41) forward back
  refine ⟨R,?_,eq⟩
  by_contra! large
  apply reject (hx.trans lt) pe' pf ph _ mid right small enough
  calc
    2^(435*(e*41-1))*y^(341*(e-1)+435*40) ≤
        R^435*(((x+i)^435)^(e-1)*((y+i)^435)^40) := by
      rw [mul_comm 435 (e*41-1),pow_mul (2:ℕ),pow_add,pow_mul y 341,pow_mul y 435]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left large _) (Nat.mul_le_mul
        (Nat.pow_le_pow_left (low.trans (Nat.pow_le_pow_left (by omega) _)) _)
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _))
    _ = (((x+i)^(e-1)*(y+i)^40)*R)^435 := by
      rw [Nat.pow_right_comm (x+i) 435, Nat.pow_right_comm (y+i) 435,mul_pow,mul_pow,mul_comm]
    _ = _ := by rw [←eq,←pow_mul,mul_comm 435]

theorem residuals {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (high : 2^87 ≤ y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    Residual (x+i) (y+i) 2 ∧ Residual (x+j) (y+j) 3 ∧ Residual (x+k) (y+k) 7 := by
  obtain ⟨r,s,t⟩ := back
  have upper := square_cube_sharp hx lt high hi hj ij sq cube
  have low : y^341 ≤ x^435 := Joint.slope high upper (by decide)
  have term {e u : ℕ} (pe : 1 ≤ e) (a : y+u ∣ (x+u)^e) (b : x+u ∣ (y+u)^41) :
      y^(341*(e-1)+435*40) ≤ ((x+u).gcd (y+u))^(435*(e*41-1)) := by
    simpa only [one_mul] using Joint.term (i:=u) hx low pe (by decide : 1 ≤ 41)
      (by simpa using a) (by simpa using b)
  have l := term (by decide) sq r
  have m := term (by decide) cube s
  have n := term (by decide) seven t
  exact ⟨one hx lt (by decide) (by decide) (by decide) (by decide) low
    (product hx lt hi hj hk ij jk ik) sq r m n (by decide),
    one hx lt (by decide) (by decide) (by decide) (by decide) low
    (product hx lt hj hi hk ij.symm ik jk) cube s l n (by decide),
    one hx lt (by decide) (by decide) (by decide) (by decide) low
    (product hx lt hk hi hj ik.symm ij jk.symm) seven t l m (by decide)⟩

theorem gap_ceiling {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (back : x+i ∣ (y+i)^41 ∧ x+j ∣ (y+j)^41 ∧ x+k ∣ (y+k)^41) :
    y < 2^804 := by
  by_contra! high
  obtain ⟨r,s,t⟩ := back
  have limit := Joint.overhead (by decide) high (product hx lt hi hj hk ij jk ik)
  have upper := square_cube_sharp hx lt ((Nat.pow_le_pow_right (by decide) (by decide)).trans high)
    hi hj ij sq cube
  have low : y^3209 ≤ x^4020 := Joint.slope high upper (by decide)
  have out := Joint.exponents hx lt (by decide) low (by decide) (by decide) (by decide)
    sq cube seven r s t (by decide) limit
  revert out
  decide +kernel

#print axioms residuals
#print axioms gap_ceiling
end ErdosWoods.Three.Benelux.Tight
