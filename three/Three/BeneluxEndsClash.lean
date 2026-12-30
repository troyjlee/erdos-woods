import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the two endpoint cofactors

Write Z = X² and Q = (2+s X(X+1))(2+s X(X−1)).
The sum S of two signed integer remainders gives a positive integer
R = sS+72Z+816. A second combination F gives the congruence
4F ≡ 640s−104880 modulo Z. Together these put an integer strictly
between zero and one.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace ErdosWoods.Three.Benelux.Dividing.Ends

def den (Z s : ℤ) := 4+4*s*Z+s^2*Z*(Z-1)

def sumNum (Z s : ℤ) := -1920-1024*Z-128*Z^2 +
    s*(8-1752*Z-744*Z^2-72*Z^3)+512*s^2*Z

def weighted (Z s : ℤ) := -104880-44912*Z-784*Z^2+48*Z^3 +
    s*(640-92928*Z-29568*Z^2)+28672*s^2*Z

def residual (Z s : ℤ) := 3264+288*Z + s*(-1920+2240*Z+160*Z^2) +
    s^2*(8-2568*Z)+512*s^3*Z

def finalNum (Z s : ℤ) := -702272-11104*Z+768*Z^2 +
    s*(181632-461888*Z+800*Z^2)+s^2*(29032+406680*Z)+2560*s^3

private theorem positive {Z s : ℤ} (high : 1000000≤Z) (lo : 1155≤s) :
    0<den Z s ∧ 0<residual Z s ∧ 0<finalNum Z s := by
  let u := Z-1000000
  let v := s-1155
  have hu : 0≤u := by unfold u;omega
  have hv : 0≤v := by unfold v;omega
  unfold den residual finalNum
  rw [show Z=u+1000000 by unfold u;ring, show s=v+1155 by unfold v;ring]
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> positivity

private theorem low_gap {Z s : ℤ} (lo : 1155≤s) (h : 610*s≤Z) :
    residual Z s < den Z s := by
  let u := Z-610*s
  let v := s-1155
  have hu : 0≤u := by unfold u;omega
  have hv : 0≤v := by unfold v;omega
  apply sub_pos.mp
  unfold residual den
  rw [show Z=u+610*s by unfold u;ring,show s=v+1155 by unfold v;ring]
  ring_nf
  positivity

private theorem high_gap {Z s : ℤ} (high : 1000000≤Z) (h : 80*Z≤s) :
    -den Z s < sumNum Z s := by
  let u := s-80*Z
  let v := Z-1000000
  have hu : 0≤u := by unfold u;omega
  have hv : 0≤v := by unfold v;omega
  apply sub_pos.mp
  unfold sumNum den
  rw [show s=u+80*Z by unfold u;ring,show Z=v+1000000 by unfold v;ring]
  ring_nf
  positivity

private theorem negative {Z s : ℤ} (high : 1000000≤Z) (lo : 1155≤s)
    (h : 10*s≤Z^2) : sumNum Z s<0 := by
  have z : 0<Z := by omega
  have p : 0<s := by omega
  unfold sumNum
  linarith only [mul_le_mul_of_nonneg_right h (show 0≤s*Z by positivity),
    mul_le_mul_of_nonneg_left high p.le, mul_pos p (show 0<Z^3 by positivity),
    mul_pos p (sq_pos_of_pos z),sq_nonneg Z,p,z]

private theorem final_bound {Z s : ℤ} (high : 1000000≤Z) (lo : 1155≤s)
    (l : Z<610*s) (h : s<80*Z) : finalNum Z s < den Z s := by
  have z : 0<Z := by omega
  have p : 0<s := by omega
  have b : finalNum Z s < 820*s*Z^2 + 410000*s^2*Z + 2560*s^3 := by
    unfold finalNum
    linarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg Z),
      mul_le_mul_of_nonneg_right high (sq_nonneg s),
      mul_le_mul_of_nonneg_left high p.le,z,sq_nonneg Z,sq_nonneg s,p]
  have w : 820*s*Z^2 + 2560*s^3 ≤ 510000*s^2*Z := by
    rcases le_total s Z with a|a
    · linarith only [mul_le_mul_of_nonneg_left l.le (show 0≤s*Z by positivity),
        mul_le_mul_of_nonneg_left a (sq_nonneg s),show 0≤s^2*Z by positivity]
    linarith only [mul_le_mul_of_nonneg_left a (show 0≤s*Z by positivity),
      mul_le_mul_of_nonneg_left h.le (sq_nonneg s),show 0≤s^2*Z by positivity]
  unfold den
  linarith only [b,w,mul_le_mul_of_nonneg_left high (show 0≤s^2*Z by positivity),
    show 0≤s^2*Z by positivity, mul_pos p z]

theorem clash {Z s S F : ℤ} (high : 1000000≤Z) (lo : 1155≤s) (cap : 10*s≤Z^2)
    (a : S*den Z s=sumNum Z s) (b : F*den Z s=weighted Z s) : False := by
  obtain ⟨q,r,f⟩ := positive high lo
  let R := s*S+72*Z+816
  have re : R*den Z s=residual Z s := by
    unfold R residual
    have k := congrArg (fun t : ℤ => s*t) a
    unfold den sumNum at k
    unfold den
    linarith only [k]
  have l : Z<610*s := by
    have pos : 0<R := pos_of_mul_pos_left (re.trans_gt r) q.le
    by_contra! bad
    linarith only [low_gap lo bad,re,mul_le_mul_of_nonneg_right (show 1≤R by omega) q.le]
  have h : s<80*Z := by
    have neg : S<0 := neg_of_mul_neg_left (a.trans_lt (negative high lo cap)) q.le
    by_contra! bad
    linarith only [high_gap high bad,a,mul_le_mul_of_nonneg_right (show S≤-1 by omega) q.le]
  have div : Z ∣ 640*s-104880-4*F := by
    refine ⟨F*(4*s+s^2*(Z-1))+44912+784*Z-48*Z^2+s*(92928+29568*Z)-28672*s^2,?_⟩
    unfold den weighted at b
    linarith only [b]
  obtain ⟨M,m⟩ := div
  have v : (5*R-4*M)*den Z s=finalNum Z s := by
    apply mul_left_cancel₀ (by omega : Z≠0)
    have e := congrArg (fun t : ℤ => t*den Z s) m
    have k := congrArg (fun t : ℤ => Z*t) re
    unfold den at e k b ⊢
    unfold residual at k
    unfold weighted at b
    unfold finalNum
    linarith only [e,k,b]
  have u : 0<5*R-4*M := pos_of_mul_pos_left (v.trans_gt f) q.le
  linarith only [v,final_bound high lo l h,
    mul_le_mul_of_nonneg_right (show 1≤5*R-4*M by omega) q.le]

#print axioms clash
end ErdosWoods.Three.Benelux.Dividing.Ends
