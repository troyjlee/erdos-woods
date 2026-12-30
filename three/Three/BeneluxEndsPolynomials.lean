import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two cubic polynomials for the tenth-power endpoint test

Write Z = X². The polynomials below give integral quotients after division
by (2+sX(X+1))(2+sX(X−1)). Subtract 281 times the second from the
first to remove Z³, then use the remaining positive terms to bound Z.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

def cn (Z s : ℤ) := -47765664-12420032*Z-107872*Z^2+4496*Z^3 +
    s*(2935376-38475008*Z-7705984*Z^2)+s^2*(348172+16717812*Z)+22528*s^3

def hn (Z s : ℤ) := -170496-44256*Z-384*Z^2+16*Z^3 +
    s*(10736-137280*Z-27456*Z^2)+s^2*(1236+59884*Z)+s^3*(80-80*Z)

def bn (Z s : ℤ) := 143712+15904*Z+32*Z^2 +
    s*(-81440+100672*Z+9152*Z^2)+s^2*(856-109592*Z)+s^3*(48+22480*Z)

theorem subtract (Z s : ℤ) : cn Z s-281*hn Z s=bn Z s := by
  unfold cn hn bn
  ring

theorem small {Z s q B : ℤ} (high : 409600000000≤Z)
    (lo : 1155≤s) (up : s≤4000) (eq : q=4+4*s*Z+s^2*Z*(Z-1)) (qpos : 0<q)
    (b : B*q=bn Z s) : False := by
  let R := s*B-9152
  have z : 0<Z := by omega
  have t : 0<s := by omega
  have e : R*q=s*bn Z s-9152*q := by
    unfold R
    linarith only [congrArg (fun a : ℤ => s*a) b]
  have bound : 0<s*bn Z s-9152*q ∧ s*bn Z s-9152*q<q := by
    have a : s^2≤16000000 := by nlinarith only [up,t]
    have h : 22480*s^4*Z ≤ 359680000000*s^2*Z := by
      linarith only [mul_le_mul_of_nonneg_right a (show 0≤s^2*Z by positivity)]
    have g : 48*s^4 ≤ 768000000*s^2 := by
      linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg s)]
    rw [eq]
    unfold bn
    constructor
    · let u := Z-409600000000
      let v := s-1155
      have hu : 0≤u := by unfold u;omega
      have hv : 0≤v := by unfold v;omega
      rw [show Z=u+409600000000 by unfold u;ring,show s=v+1155 by unfold v;ring]
      ring_nf;positivity
    have i := mul_le_mul_of_nonneg_right high (show 0≤s^2*Z by positivity)
    have j := mul_le_mul_of_nonneg_right lo (show 0≤s*Z^2 by positivity)
    have k := mul_le_mul_of_nonneg_right lo (show 0≤s*Z by positivity)
    have l := mul_le_mul_of_nonneg_right high (sq_nonneg s)
    have m := mul_le_mul_of_nonneg_right high (show 0≤s^3 by positivity)
    linarith only [h,g,i,j,k,l,m,mul_le_mul_of_nonneg_right high t.le,
      sq_nonneg s,show 0≤s^2*Z by positivity,show 0≤s*Z^2 by positivity,
      show 0≤s^3 by positivity,t]
  have pos := pos_of_mul_pos_left (e.trans_gt bound.1) qpos.le
  linarith only [bound.2,e,mul_le_mul_of_nonneg_right (show 1≤R by omega) qpos.le]

theorem medium {Z s q B : ℤ} (p : 4000≤s)
    (eq : q=4+4*s*Z+s^2*Z*(Z-1)) (qpos : 0<q) (b : B*q=bn Z s)
    (ok : 0<B → 3≤B) :
    Z<40000*s := by
  by_contra! bad
  have e : 0<bn Z s ∧ bn Z s<3*q := by
    let u := Z-40000*s
    let v := s-4000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    rw [eq]
    unfold bn
    rw [show Z=u+40000*s by unfold u;ring,show s=v+4000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have pos := pos_of_mul_pos_left (b.trans_gt e.1) qpos.le
  linarith only [e.2,b,mul_le_mul_of_nonneg_right (ok pos) qpos.le]

theorem large {Z s q B : ℤ} (p : 20000≤s)
    (eq : q=4+4*s*Z+s^2*Z*(Z-1)) (qpos : 0<q) (b : B*q=bn Z s)
    (ok : 0<B → 3≤B) :
    Z<10000*s := by
  by_contra! bad
  have e : 0<bn Z s ∧ bn Z s<3*q := by
    let u := Z-10000*s
    let v := s-20000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    rw [eq]
    unfold bn
    rw [show Z=u+10000*s by unfold u;ring,show s=v+20000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have pos := pos_of_mul_pos_left (b.trans_gt e.1) qpos.le
  linarith only [e.2,b,mul_le_mul_of_nonneg_right (ok pos) qpos.le]

theorem largest {Z s q B : ℤ} (p : 100000≤s)
    (eq : q=4+4*s*Z+s^2*Z*(Z-1)) (qpos : 0<q) (b : B*q=bn Z s)
    (ok : 0<B → 3≤B) :
    Z<8000*s := by
  by_contra! bad
  have e : 0<bn Z s ∧ bn Z s<3*q := by
    let u := Z-8000*s
    let v := s-100000
    have hu : 0≤u := by unfold u;omega
    have hv : 0≤v := by unfold v;omega
    rw [eq]
    unfold bn
    rw [show Z=u+8000*s by unfold u;ring,show s=v+100000 by unfold v;ring]
    constructor <;> apply sub_pos.mp <;> ring_nf <;> positivity
  have pos := pos_of_mul_pos_left (b.trans_gt e.1) qpos.le
  linarith only [e.2,b,mul_le_mul_of_nonneg_right (ok pos) qpos.le]

#print axioms small
#print axioms medium
#print axioms large
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
