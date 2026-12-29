import Three.BeneluxReverseSum
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp

/-!
# A rational obstruction for the reverse divisibilities

Assume the three larger entries divide the corresponding fourth powers.
If X^s divides Y^p at a position, its contribution is s/(4p−s).
The numerator may be zero, which allows a condition to be omitted.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Fourths

private theorem scaled {X Y s p A B : ℕ} (hs : s ≤ p) (eq : 4*p-s=A) (h : X^s ∣ Y^p) :
    3*(s*B) ≤ A*B ∧ X^(4*(s*B)) ∣ Y^(A*B+s*B) := by
  constructor
  · rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · have u := pow_dvd_pow_of_dvd h (4*B)
    rw [←pow_mul,←pow_mul, show s*(4*B)=4*(s*B) by ring,
      show p*(4*B) = A*B+s*B by rw [←add_mul,show A+s=4*p by omega];ring] at u
    exact u

private theorem rational {A B C s t u L M : ℕ} (a : 0 < A) (b : 0 < B) (c : 0 < C)
    (m : 0 < M)
    (h : M*(s*(B*C)+t*(A*C)+u*(A*B)) < L*(A*B*C)) :
    (s:ℚ)/A + (t:ℚ)/B + (u:ℚ)/C < (L:ℚ)/M := by
  have q : (M:ℚ)*(s*(B*C : ℚ)+t*(A*C : ℚ)+u*(A*B : ℚ)) < L*(A*B*C : ℚ) := by
    exact_mod_cast h
  field_simp
  nlinarith only [q]

theorem reverse_ratios {x y s t u p q r : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^56 < y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : s ≤ p) (ht : t ≤ q) (hu : u ≤ r)
    (d : x^s ∣ y^p) (e : (x+1)^t ∣ (y+1)^q) (f : (x+2)^u ∣ (y+2)^r) :
    (s:ℚ)/(4*p-s) + (t:ℚ)/(4*q-t) + (u:ℚ)/(4*r-u) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99 := by
  let A := 4*p-s
  let B := 4*q-t
  let C := 4*r-u
  have pa : 0 < A := by unfold A; omega
  have pb : 0 < B := by unfold B; omega
  have pc : 0 < C := by unfold C; omega
  obtain ⟨i,l⟩ := scaled (A:=A) (B:=B*C) hs rfl d
  obtain ⟨j,m⟩ := scaled (A:=B) (B:=A*C) ht rfl e
  obtain ⟨k,o⟩ := scaled (A:=C) (B:=A*B) hu rfl f
  rw [← mul_assoc A B C] at i l
  rw [show B*(A*C) = A*B*C by ring] at j m
  rw [mul_comm C (A*B)] at k o
  have h := reverse_sum hx lt high a b c (Nat.mul_pos (Nat.mul_pos pa pb) pc) i j k l m o
  have ac : (A:ℚ) = 4*p-s := by unfold A; rw [Nat.cast_sub (by omega)];push_cast;rfl
  have bc : (B:ℚ) = 4*q-t := by unfold B; rw [Nat.cast_sub (by omega)];push_cast;rfl
  have cc : (C:ℚ) = 4*r-u := by unfold C; rw [Nat.cast_sub (by omega)];push_cast;rfl
  rw [←ac,←bc,←cc]
  split
  · exact rational pa pb pc (by decide) h.1
  · rename_i odd
    exact rational pa pb pc (by decide) (h.2 odd)

theorem reverse_exponents {x y p q r : ℕ} (hx : 0 < x) (lt : x < y) (high : 2^56 < y)
    (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (d : x ∣ y^p) (e : x+1 ∣ (y+1)^q) (f : x+2 ∣ (y+2)^r) :
    (1:ℚ)/(4*p-1) + (1:ℚ)/(4*q-1) + (1:ℚ)/(4*r-1) <
      if 2 ∣ y then (125:ℚ)/462 else 25/99 := by
  simpa only [Nat.cast_one] using reverse_ratios hx lt high a b c hp hq hr
    (show 1 ≤ p from hp) (show 1 ≤ q from hq) (show 1 ≤ r from hr)
    (by simpa only [pow_one] using d) (by simpa only [pow_one] using e) (by simpa only [pow_one] using f)

#print axioms reverse_ratios
#print axioms reverse_exponents
end ErdosWoods.Three.Benelux.Fourths
