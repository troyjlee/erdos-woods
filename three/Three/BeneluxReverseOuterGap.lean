import Three.Benelux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The discriminant of two endpoint fourth powers

For the central height X and the integral slope d, match the four
leading coefficients of the square root of the discriminant. After
clearing 2048 the error has degree two in X. Its leading coefficient
has one sign between d = 8 and 36 inclusive, the other sign elsewhere.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Reverse.Outer

def discr (X d : ℤ) :=
  16*X^6 - 2*d*X^5 + 28*X^4 - 12*d*X^3 + (d^2-8)*X^2 + 2*d*X

private def approx (X d : ℤ) :=
  8192*X^3 - 512*d*X^2 + (7168-16*d^2)*X - (2624*d+d^3)

private def lead (d : ℤ) := 1280*d^4 - 1736704*d^2 + 84934656

private def tail (X d : ℤ) :=
  (32*d^5 + 69632*d^3 - 46006272*d)*X + (d^3+2624*d)^2

private theorem identity (X d : ℤ) :
    (approx X d)^2 - 2048^2*discr X d = lead d*X^2 + tail X d := by
  unfold approx discr lead tail
  ring

private theorem sign {d : ℤ} (hd : 0 ≤ d) :
    1000000 ≤ lead d ∨ (lead d ≤ -1000000 ∧ d ≤ 36) := by
  unfold lead
  rcases (show d≤7 ∨ (8≤d ∧ d≤36) ∨ 37≤d by omega) with small|⟨lo,hi⟩|big
  · left
    have b := pow_le_pow_left₀ hd small 2
    nlinarith only [b,sq_nonneg (d^2-49)]
  · right
    refine ⟨?_,hi⟩
    have b := pow_le_pow_left₀ (by decide : (0:ℤ)≤8) lo 2
    have c := pow_le_pow_left₀ hd hi 2
    nlinarith only [b,c,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  · left
    have b := pow_le_pow_left₀ (by decide : (0:ℤ)≤37) big 2
    nlinarith only [b,mul_nonneg (sq_nonneg d) (sub_nonneg.mpr b)]

private theorem separate {X d : ℤ} (hx : 16000 ≤ X) (hd : 0 ≤ d)
    (lo : 1000*d^2 ≤ X) (hi : d^4 ≤ 3*X) :
    6000*X^3 ≤ approx X d ∧
    -(10000*X^3) < lead d*X^2 + tail X d ∧
    lead d*X^2 + tail X d < 10000*X^3 ∧
    lead d*X^2 + tail X d ≠ 0 := by
  have x : 0 < X := by omega
  have xx := mul_le_mul_of_nonneg_right hx x.le
  have xxx := mul_le_mul_of_nonneg_right hx (sq_nonneg X)
  have dd : d ≤ d^2 := by
    rcases eq_or_lt_of_le hd with h|h
    · rw [←h];norm_num
    · nlinarith only [show 1 ≤ d by omega]
  have small : 1000*d ≤ X := by omega
  have cube : d^3 ≤ X := by
    rcases (show d≤3 ∨ 3≤d by omega) with h|h
    · have := pow_le_pow_left₀ hd h 3
      omega
    · nlinarith only [hi,mul_le_mul_of_nonneg_left h (pow_nonneg hd 3)]
  have last : (d^3+2624*d)^2 ≤ 16*X^2 := by
    have := pow_le_pow_left₀ (by positivity : 0 ≤ d^3+2624*d)
      (show d^3+2624*d ≤ 4*X by omega) 2
    nlinarith only [this]
  have bottom : -50000*X^2 ≤ tail X d := by
    unfold tail
    nlinarith only [mul_le_mul_of_nonneg_right small x.le, sq_nonneg (d^3+2624*d),
      show 0 ≤ d^5*X by positivity,show 0 ≤ d^3*X by positivity,sq_nonneg X]
  have top : tail X d ≤ 100*X^3 := by
    unfold tail
    nlinarith only [last,xxx,mul_le_mul_of_nonneg_right cube x.le,
      mul_le_mul_of_nonneg_right hi (show 0 ≤ d*X by positivity),
      mul_le_mul_of_nonneg_right small (sq_nonneg X),show 0≤d*X by positivity,
      show 0 ≤ X^3 by positivity]
  have low : -2000*X ≤ lead d := by
    unfold lead
    nlinarith only [lo,sq_nonneg (d^2),x]
  have high : lead d ≤ 9200*X := by
    unfold lead
    nlinarith only [hi,hx,sq_nonneg d]
  refine ⟨?_,?_,?_,?_⟩
  · unfold approx
    nlinarith only [mul_le_mul_of_nonneg_right lo x.le,
      mul_le_mul_of_nonneg_right small (sq_nonneg X),cube,small,xx,xxx,x]
  · nlinarith only [bottom,mul_le_mul_of_nonneg_right low (sq_nonneg X),xxx,pow_pos x 3]
  · nlinarith only [top,mul_le_mul_of_nonneg_right high (sq_nonneg X),pow_pos x 3]
  · rcases sign hd with a|⟨b,c⟩
    · nlinarith only [bottom,mul_le_mul_of_nonneg_right a (sq_nonneg X),pow_pos x 2]
    · have fifth : d^5 ≤ 108*X := by
        nlinarith only [mul_le_mul_of_nonneg_left hi hd, mul_le_mul_of_nonneg_right c x.le]
      unfold tail
      nlinarith only [last, mul_le_mul_of_nonneg_right b (sq_nonneg X),
        mul_le_mul_of_nonneg_right cube x.le,mul_le_mul_of_nonneg_right fifth x.le,
        show 0 ≤ d*X by positivity,pow_pos x 2]

theorem no_square {X d z : ℤ} (hx : 16000 ≤ X) (hd : 0 ≤ d)
    (lo : 1000*d^2 ≤ X) (hi : d^4 ≤ 3*X) (sq : z^2 = discr X d) : False := by
  obtain ⟨big,bot,top,ne⟩ := separate hx hd lo hi
  let a : ℤ := |2048*z|
  have eq : (approx X d)^2 - a^2 = lead d*X^2 + tail X d := by
    unfold a
    rw [sq_abs,mul_pow,sq,identity]
  have pos : 1 ≤ X^3 := by nlinarith only [pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 16000) hx 3]
  have p : 0 ≤ a := abs_nonneg _
  rcases lt_trichotomy a (approx X d) with lt|same|gt
  · have h := pow_le_pow_left₀ p (show a ≤ approx X d-1 by omega) 2
    nlinarith only [top,eq,big,h,pos]
  · exact ne (by rw [←eq,same,sub_self])
  · have h := pow_le_pow_left₀ (by omega : 0 ≤ approx X d+1)
      (show approx X d+1 ≤ a by omega) 2
    nlinarith only [bot,eq,big,h,pos]

#print axioms no_square
end ErdosWoods.Three.Benelux.Reverse.Outer
