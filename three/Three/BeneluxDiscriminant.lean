import Three.BeneluxRemainder

/-!
# A square discriminant in the simultaneous cubic case

Put x = a³/b, y = (a+1)³/(b+1) and t = y-x. The remainder n determines
27(x+y) as a linear polynomial in 2a+1. Substituting into the equation
for xy gives a quadratic in 2a+1. Its discriminant is close to a square.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.CubicCaps

private theorem complete {a b x y t n : ℤ}
    (hx : a^3 = b*x) (hy : (a+1)^3 = (b+1)*y) (ht : y = x+t)
    (e : 9*((a+2)*x+y)+2*x*y = n+x^2+y^2+9*a*y) :
    (9*n*(2*a+1)-2*t*(t^2+n+27))^2 =
      (t*(2*t^2+3*n+54))^2 + 3*n*(n-288)*t^2 + n^2*(4*n-27) := by
  let A := 2*a+1
  let S := 2*(n+t^2)+9*A*t
  have hS : S = 27*(x+y) := by
    unfold S A
    rw [ht] at e ⊢
    nlinarith only [e]
  have eq : 27*S*(3*A^2+1)-729*t*(A^3+3*A) = 2*S^2-1458*t^2 := by
    rw [hS]
    unfold A
    rw [ht] at hy ⊢
    nlinarith only [congrArg (· * (x+t)) hx, congrArg (· * x) hy]
  unfold S A at eq
  nlinarith only [congrArg (· * n) eq]

/-- The two integral coordinates, including the square discriminant.
The absolute value selects the nonnegative square root. -/
theorem discriminant {a b n : ℕ} (ha : 0 < a) (lt : a < b)
    (cap : b ∣ a^3) (cap' : b+1 ∣ (a+1)^3)
    (h : n*(b*(b+1))^2 + 15*a^2*b^2 + a^6 =
      (18*a+9)*b^3 + (12*a+8)*b^2 + (6*a^5+15*a^4+20*a^3)*b) :
    ∃ t : ℕ, t*(b*(b+1)) + a^3 = (3*a^2+3*a+1)*b ∧
      ∃ k : ℤ, 0 ≤ k ∧ k^2 =
        ((t:ℤ)*(2*t^2+3*n+54))^2 + 3*(n:ℤ)*(n-288)*t^2 + (n:ℤ)^2*(4*n-27) := by
  obtain ⟨x,hx⟩ := cap
  obtain ⟨y,hy⟩ := cap'
  have xy : x ≤ y := by
    have bl := Nat.mul_le_mul_left (a^2) lt.le
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (ha.trans lt) (Nat.succ_pos b))
    nlinarith only [congrArg (· * (b+1)) hx,congrArg (· * b) hy, bl,
      Nat.zero_le (a*b), Nat.zero_le (a^2*b), Nat.zero_le b]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le xy
  refine ⟨t, ?_, |9*(n:ℤ)*(2*a+1)-2*t*(t^2+n+27)|, abs_nonneg _, ?_⟩
  · rw [ht] at hy
    nlinarith only [congrArg (· * b) hx, congrArg (· * (b+1)) hx,
      congrArg (· * b) hy, hx]
  · rw [sq_abs]
    exact complete (x := x) (y := y) (b := b) (by exact_mod_cast hx)
      (by exact_mod_cast hy) (by exact_mod_cast ht)
      (by exact_mod_cast linear (ha.trans lt) hx hy h)

#print axioms discriminant
end ErdosWoods.Three.Benelux.CubicCaps
