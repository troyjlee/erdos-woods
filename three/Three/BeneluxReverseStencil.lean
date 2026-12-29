import Three.Benelux
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A mixed cubic and quartic difference

Let X and X+s be two positions in the smaller window. Remove (X+4s)
times the first cubic cofactor from the second quartic one. This cancels
the leading fourth and third powers, so the resulting integer is bounded
at quadratic height. The sign of s is unrestricted.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Reverse

def defect (x i j a b : ℕ) : ℤ :=
  b - ((x:ℤ)+i+4*((j:ℤ)-i))*a

private theorem estimate {x X Y s A B C : ℤ}
    (hx : 512 ≤ x) (lo : x ≤ X) (hi : X ≤ x+2) (hy : x^2 ≤ 2*Y)
    (hs : s = -2 ∨ s = -1 ∨ s = 1 ∨ s = 2)
    (pa : 0 ≤ A) (ea : X^3 = Y*A) (eb : (X+s)^4 = (Y+s)*B) (ec : C = B-(X+4*s)*A) :
    0 < (Y+s)*C ∧ (Y+s)*C ≤ 32*x^2 ∧ ((s = -1 ∨ s = 1) → (Y+s)*C ≤ 10*x^2) := by
  have xpos : 0 < x := by omega
  have xx : 512*x ≤ x^2 := by nlinarith only [mul_le_mul_of_nonneg_right hx xpos.le]
  have over : A ≤ 3*x := by
    have h : X^3 ≤ (x+2)^3 := pow_le_pow_left₀ (by omega) hi _
    apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
    nlinarith only [h,ea,xx,hx,mul_le_mul_of_nonneg_right hy pa,
      mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have core : 0 ≤ (X+4*s)*A ∧ (X+4*s)*A ≤ (x+10)*3*x := by
    have left : 0 ≤ X+4*s := by omega
    have upper : X+4*s ≤ x+10 := by omega
    rw [mul_assoc (x+10)]
    exact ⟨mul_nonneg left pa,mul_le_mul upper over pa (by omega)⟩
  have row : (Y+s)*C = 6*s^2*X^2 + 4*s^3*X+s^4 - s*((X+4*s)*A) := by
    linear_combination -eb + (X+4*s)*ea + (Y+s)*ec
  have sqLo : x^2 ≤ X^2 := pow_le_pow_left₀ xpos.le lo 2
  have sqHi : X^2 ≤ (x+2)^2 := pow_le_pow_left₀ (by omega) hi 2
  rw [row]
  rcases hs with rfl|rfl|rfl|rfl <;> norm_num <;>
    constructor <;> try constructor
  all_goals nlinarith only [hx,xx,lo,hi,sqLo,sqHi,core.1,core.2]

/-- Uniform bounds for the positive mixed difference in both orientations. -/
theorem estimate_defect {x y i j a b : ℕ} (large : 512 ≤ x) (quad : x^2 < 2*y)
    (hi : i ≤ 2) (hj : j ≤ 2) (ij : i ≠ j)
    (ea : (x+i)^3 = (y+i)*a) (eb : (x+j)^4 = (y+j)*b) :
    0 < defect x i j a b ∧ (y:ℤ)*defect x i j a b ≤ 32*(x:ℤ)^2 ∧
    ((j+1=i ∨ i+1=j) → (y:ℤ)*defect x i j a b ≤ 10*(x:ℤ)^2) := by
  zify at ea eb quad large
  have eq : (x:ℤ)+i+(j-i:ℤ) = x+j := by ring
  have eq' : (y:ℤ)+i+(j-i:ℤ) = y+j := by ring
  have E := estimate (x:=x) (Y:=(y:ℤ)+i) (X:=(x:ℤ)+i) (s:=(j:ℤ)-i)
    (A:=a) (B:=b) (C:=defect x i j a b)
    large (by omega) (by omega) (by omega) (by omega) (by omega)
    ea (by rw [eq,eq'];exact eb) rfl
  rw [eq'] at E
  have pos : 0 < defect x i j a b := pos_of_mul_pos_right E.1 (by omega)
  have h := mul_le_mul_of_nonneg_right (show (y:ℤ) ≤ y+j by omega) pos.le
  exact ⟨pos,h.trans E.2.1,fun _ => h.trans (E.2.2 (by omega))⟩

#print axioms estimate_defect
end ErdosWoods.Three.Benelux.Reverse
