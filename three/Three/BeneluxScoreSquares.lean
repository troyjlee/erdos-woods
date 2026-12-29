import Three.BeneluxScoreFrame

/-!
# Two square endpoint quotients force a larger gap

If the quotients are u² and v² then u² - v² = sX for X = x+1.
The integer d = (u-v)² satisfies
  2d · sX² + 4d = s²X² + d².
The strict inequality 2d > s saves a full factor of X².
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Shared

private theorem square_separation {s X d t : ℕ} (big : 9 ≤ s) (hx : 2 ≤ X)
    (le : d ≤ t) (sum : d+t=4+2*s*X^2) (prod : d*t=s^2*X^2) : X^2 < s := by
  have xp := Nat.pow_le_pow_left hx 2
  have sp : 0 < s := by omega
  have large := Nat.mul_le_mul big xp
  have eq : 2*d*(s*X^2)+4*d = s*(s*X^2)+d^2 := by
    linarith only [prod,congrArg (fun z : ℕ => d*z) sum]
  have small : d < s := by
    by_contra! h
    have st : s*X^2 < t := by linarith only [le,sum]
    have hh := Nat.mul_lt_mul_of_le_of_lt h st (sp.trans_le h)
    rw [prod] at hh
    linarith only [hh]
  have four : 4 < d := by
    by_contra! h
    have u := Nat.mul_le_mul_right (s*X^2) big
    have v := Nat.mul_le_mul_right (s*X^2) (show 2*d ≤ 8 by omega)
    nlinarith only [h,large,v,u,eq,Nat.zero_le (d^2)]
  have step : s < 2*d := by
    by_contra! h
    have u := Nat.mul_le_mul_right (s*X^2) h
    have v := Nat.mul_lt_mul_of_pos_right four (show 0 < d by omega)
    nlinarith only [u,v,eq]
  have u := Nat.mul_le_mul_right (s*X^2) step
  have bound : s*X^2 < d^2 := by
    rw [Nat.succ_mul] at u
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  rw [←sq]
  exact bound.trans (Nat.pow_lt_pow_left small (by decide))

/-- The square-quotient estimate needs no assumption on prime support. -/
theorem square_score_gap {x y s u v : ℕ} (hx : 0 < x) (lt : x < y) (big : 9 ≤ s)
    (eq : 2*(y-x) = x*(x+1)*(x+2)*s)
    (left : y = x*u^2) (right : y+2 = (x+2)*v^2) :
    (x+1)^2 < s := by
  have d : 2*y = 2*x + x*(x+1)*(x+2)*s := by omega
  have a : 2*u^2 = 2+(x+1)*(x+2)*s := by
    apply Nat.eq_of_mul_eq_mul_left hx
    linarith only [left,d]
  have b : 2*v^2 = 2+x*(x+1)*s := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+2)
    linarith only [right,d]
  have step : v^2+s*(x+1)=u^2 := by linarith only [a,b]
  have le : v ≤ u := by
    by_contra! h
    have := Nat.pow_lt_pow_left h (by decide : 2≠0)
    omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  apply square_separation (d:=n^2) (t:=(2*v+n)^2) big (by omega)
    (Nat.pow_le_pow_left (by omega) 2)
  · linarith only [a,b]
  have k : n*(2*v+n) = s*(x+1) := by linarith only [step]
  rw [←mul_pow,k,mul_pow]

#print axioms square_score_gap
end ErdosWoods.Three.Benelux.Shared
