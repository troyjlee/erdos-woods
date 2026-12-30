import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A ceiling for the paired tenth-power multiplier

After shifting to the positive quadrant, the second numerator lies
strictly between the two adjacent multiples ±Q. It must vanish.
Adding suitable multiples of that numerator to the first eliminates
the top mixed term, trapping S strictly between −511 and −510.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

def Q (Z s : ℤ) := 4+4*s*Z+s^2*Z*(Z-1)

def sn (Z s : ℤ) := -8032-6112*Z-2080*Z^2-160*Z^3
  +s*(8-7744*Z-5104*Z^2-1408*Z^3-88*Z^4)+2048*s^2*Z

def jn (Z s : ℤ) := 73984+38944*Z+6016*Z^2+16*Z^3
  +s*(-784+66880*Z+28864*Z^2+3520*Z^3)-s^2*(44+20436*Z)

set_option maxHeartbeats 1000000 in
private theorem shifted {Z s : ℤ} (high : 1000000≤Z) (big : 3520*Z≤s) :
    0 < Q Z s + jn Z s ∧ 0 < Q Z s - jn Z s ∧
    0 < 40*(sn Z s + 511*Q Z s) + (Z+8)*jn Z s ∧
    0 < -40*(sn Z s + 510*Q Z s) - Z*jn Z s := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le big
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le high
  unfold Q jn sn
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> positivity

theorem ceiling_3520 {Z s S J : ℤ} (high : 1000000≤Z)
    (a : S*Q Z s=sn Z s) (b : J*Q Z s=jn Z s) : s<3520*Z := by
  by_contra! big
  obtain ⟨jl,ju,sl,su⟩ := shifted high big
  have pos : 0<Q Z s := by linarith only [jl,ju]
  have zero : J=0 := by
    rcases lt_trichotomy J 0 with l|e|r
    · have h : J≤ -1 := by omega
      linarith only [mul_le_mul_of_nonneg_right h pos.le,b,jl]
    · exact e
    have h : 1≤J := by omega
    linarith only [mul_le_mul_of_nonneg_right h pos.le,b,ju]
  rw [zero,zero_mul] at b
  rw [←b,mul_zero] at sl su
  rcases le_or_gt S (-511) with l|r
  · linarith only [mul_le_mul_of_nonneg_right l pos.le,a,sl]
  have h : -510≤S := by omega
  linarith only [mul_le_mul_of_nonneg_right h pos.le,a,su]

theorem ceiling {Z s S J : ℤ} (high : 1000000≤Z)
    (a : S*Q Z s=sn Z s) (b : J*Q Z s=jn Z s) : s<4000*Z := by
  have := ceiling_3520 high a b
  omega

#print axioms ceiling_3520
#print axioms ceiling
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
