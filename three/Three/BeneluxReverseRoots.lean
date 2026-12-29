import Three.BeneluxReverseTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Soundness of the endpoint quadratic test, including its linear degeneracy. -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reverse.Edge

private theorem gap {a z : ℤ} (ha : 5 < a)
    (eq : z^2 = a^2-9) : False := by
  have h : (z.natAbs:ℤ)^2 = z^2 := by
    rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = _) with h|h <;> nlinarith only [h]
  rcases lt_or_ge (z.natAbs:ℤ) a with low|high
  · have lo : 0 ≤ (z.natAbs:ℤ) := by omega
    nlinarith only [h,eq,ha,pow_le_pow_left₀ lo (show (z.natAbs:ℤ) ≤ a-1 by omega) 2]
  · nlinarith only [h,eq,pow_le_pow_left₀ (by omega : 0 ≤ a) high 2]

private theorem bound_root {m a z : ℤ} (eq : m*((z+1)*(z+2)) = 4*(a+3*z+2)^2)
    (large : 999 ≤ z.natAbs) (test : pass m a) : False := by
  let w := 2*(m-36)*z+(3*m-24*(a+2))
  have sq : w^2 = delta m a := by
    unfold w delta
    linear_combination 4*(m-36)*eq
  have root : (delta m a).natAbs.sqrt = w.natAbs := by
    rw [←sq, Int.natAbs_pow, Nat.sqrt_eq']
  rcases test with rfl|neg|miss|low
  · rcases (show 999 ≤ z ∨ z ≤ -999 by omega) with pos|neg
    · exact gap (by omega : 5 < 6*z+9) (z:=2*(a+3*z+2)) (by linear_combination -eq)
    · exact gap (by omega : 5 < -(6*z+9)) (z:=2*(a+3*z+2)) (by linear_combination -eq)
  · exact neg.not_ge (sq ▸ sq_nonneg w)
  · rw [root,←sq] at miss
    rcases Int.natAbs_eq_iff.mp (rfl : w.natAbs = _) with h|h <;> apply miss <;> nlinarith only [h]
  · rw [root] at low
    have h := Int.natAbs_add_le (-(3*m-24*(a+2))) w
    rw [Int.natAbs_neg,show -(3*m-24*(a+2))+w = 2*(m-36)*z by unfold w;ring,
      Int.natAbs_mul, Int.natAbs_mul] at h
    exact low.not_ge ((Nat.mul_le_mul_left _ large).trans h)

theorem no_root {X A M N : ℕ} {s : ℤ} (large : 999 ≤ X) (hs : s=1 ∨ s = -1)
    (hn : (N:ℤ) = (X+s)*(X+2*s))
    (hm : (M:ℤ)*N = 4*((A:ℤ)+3*s*X+2)^2)
    (test : pass M A) : False := by
  apply bound_root (z:=s*X) _ _ test
  · rw [hn] at hm
    rcases hs with rfl|rfl <;> linear_combination hm
  · rw [Int.natAbs_mul]
    rcases hs with rfl|rfl <;> simpa

#print axioms no_root
end ErdosWoods.Three.Benelux.Reverse.Edge
