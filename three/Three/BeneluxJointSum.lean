import Three.BeneluxJointTerm
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-!
# A sum bound with arbitrary exponents in both directions

Three separate lower bounds on powers of the gcds can use three
different denominators. The right hand side comes from a single
upper bound on their product.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Joint

theorem fractions {A B C s t u L M : ℕ} (a : 0 < A) (b : 0 < B) (c : 0 < C)
    (m : 0 < M)
    (h : M*(s*(B*C)+t*(A*C)+u*(A*B)) < L*(A*B*C)) :
    (s:ℚ)/A + (t:ℚ)/B + (u:ℚ)/C < (L:ℚ)/M := by
  have q : (M:ℚ)*(s*(B*C : ℚ)+t*(A*C : ℚ)+u*(A*B : ℚ)) < L*(A*B*C : ℚ) := by
    exact_mod_cast h
  field_simp
  nlinarith only [q]

theorem sum {y g f r A B C s t u L M : ℕ} (py : 0 < y)
    (a : 0 < A) (b : 0 < B) (c : 0 < C) (m : 0 < M)
    (left : y^s ≤ g^A) (mid : y^t ≤ f^B) (right : y^u ≤ r^C)
    (total : (g*f*r)^M < y^L) :
    (s:ℚ)/A + (t:ℚ)/B + (u:ℚ)/C < (L:ℚ)/M := by
  have lower : y^(s*(B*C)+t*(A*C)+u*(A*B)) ≤ (g*f*r)^(A*B*C) := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left left (B*C))
      (Nat.pow_le_pow_left mid (A*C))) (Nat.pow_le_pow_left right (A*B))
    rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul] at h
    rw [mul_pow,mul_pow,pow_add,pow_add]
    rwa [←mul_assoc A,show B*(A*C) = A*B*C by ring,mul_comm C (A*B)] at h
  apply fractions a b c m
  apply lt_of_not_ge
  intro bad
  have h := (Nat.pow_le_pow_left lower M).trans_lt (by
    rw [Nat.pow_right_comm]
    exact Nat.pow_lt_pow_left total (Nat.mul_pos (Nat.mul_pos a b) c).ne' :
    ((g*f*r)^(A*B*C))^M < (y^L)^(A*B*C))
  rw [←pow_mul, ←pow_mul,mul_comm _ M] at h
  exact h.not_ge (Nat.pow_le_pow_right py bad)

theorem overhead {g f r y L : ℕ} (hl : 0 < L) (high : 2^L ≤ y)
    (total : g*f*r < 2*y) : (g*f*r)^L < y^(L+1) := by
  apply (Nat.pow_lt_pow_left total hl.ne').trans_le
  rw [mul_pow,pow_succ']
  exact Nat.mul_le_mul_right _ high

theorem exponents {x y i j k u v e f h p q r L M : ℕ}
    (hx : 0 < x) (lt : x < y) (pv : 0 < v) (low : y^u ≤ x^v)
    (e₁ : 1 < e*p) (e₂ : 1 < f*q) (e₃ : 1 < h*r)
    (a : y+i ∣ (x+i)^e) (b : y+j ∣ (x+j)^f) (c : y+k ∣ (x+k)^h)
    (d : x+i ∣ (y+i)^p) (z : x+j ∣ (y+j)^q) (w : x+k ∣ (y+k)^r)
    (m : 0 < M)
    (total : ((x+i).gcd (y+i)*(x+j).gcd (y+j)*(x+k).gcd (y+k))^M < y^L) :
    (↑(u*(e-1)+v*(p-1)) : ℚ)/↑(v*(e*p-1)) +
    (↑(u*(f-1)+v*(q-1)) : ℚ)/↑(v*(f*q-1)) +
    (↑(u*(h-1)+v*(r-1)) : ℚ)/↑(v*(h*r-1)) < (L:ℚ)/M := by
  have one {s t l : ℕ} (pair : 1 < s*t) (a : y+l ∣ (x+l)^s)
      (d : x+l ∣ (y+l)^t) :
      y^(u*(s-1)+v*(t-1)) ≤ ((x+l).gcd (y+l))^(v*(s*t-1)) := by
    have both := Nat.pos_of_mul_pos_left (show 0 < s*t by omega)
    have also := Nat.pos_of_mul_pos_right (show 0 < s*t by omega)
    simpa only [one_mul] using term (i:=l) hx low (show 1 ≤ s by omega)
      (show 1 ≤ t by omega) (by simpa using a) (by simpa using d)
  exact sum (hx.trans lt) (Nat.mul_pos pv (by omega)) (Nat.mul_pos pv (by omega))
    (Nat.mul_pos pv (by omega)) m (one e₁ a d) (one e₂ b z) (one e₃ c w) total

#print axioms sum
#print axioms exponents
end ErdosWoods.Three.Benelux.Joint
