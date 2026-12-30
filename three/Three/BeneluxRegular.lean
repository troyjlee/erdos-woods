import Three.BeneluxCenterNine

/-!
# The endpoint divisor in the regular ninth-power branch

Put X=RS and Y=R⁸X. When X²−1 divides R⁸−1, write
R⁴−S⁴=t(X²−1). The common part of (Y²−1)/(X²−1) and X²−1
divides |4t²−25|. This keeps all the available multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Regular

private theorem parameter {R S X H : ℤ} (ex : X=R*S)
    (eq : R^8=1+H*(X^2-1)) : ∃ t : ℤ, R^4-S^4=t*(X^2-1) := by
  have e : (X^2-1) ∣ R^4*(R^4-S^4) := by
    refine ⟨H-X^2-1,?_⟩
    linear_combination eq + (X^3+X^2*(R*S)+X*(R*S)^2+(R*S)^3)*ex
  obtain ⟨i,h⟩ := e
  refine ⟨R^4*i-H*(R^4-S^4),?_⟩
  linear_combination R^4*h - (R^4-S^4)*eq

private theorem restriction {R S X M t : ℤ} (ex : X=R*S) (hp : X^2-1 ≠ 0)
    (eq : R^4-S^4=t*(X^2-1)) (me : M*(X^2-1)=R^16*X^2-1)
    {d : ℤ} (a : d ∣ M) (b : d ∣ X^2-1) : d ∣ 4*t^2-25 := by
  let H := t*R^4+X^2+1
  have e : R^8-1=H*(X^2-1) := by
    unfold H
    linear_combination R^4*eq - (X^3+X^2*(R*S)+X*(R*S)^2+(R*S)^3)*ex
  have z : M=R^16+(R^8+1)*H := by
    apply mul_right_cancel₀ hp
    linear_combination me+(R^8+1)*e
  have f : d ∣ M-(5+2*t*R^4) := by
    apply b.trans
    refine ⟨H*(R^8+1+H)+2,?_⟩
    rw [z]
    unfold H at *
    linear_combination (R^8+1+(t*R^4+X^2+1))*e
  have g : d ∣ 5+2*t*R^4 := (dvd_sub_right a).mp f
  have j : d ∣ 4*t^2*(R^8-1) := dvd_mul_of_dvd_right (by rw [e];exact dvd_mul_of_dvd_right b H) _
  convert dvd_sub (dvd_mul_of_dvd_left g (2*t*R^4-5)) j using 1
  ring

theorem parameter_bound {R S X U W H : ℕ} (hi : 1<X) (ex : X=R*S)
    (eq : R^8=1+H*(X^2-1)) (me : U*W*(X^2-1)+1=R^16*X^2) :
    ∃ t : ℤ, (R:ℤ)^4-S^4=t*((X:ℤ)^2-1) ∧
      (U*W).gcd (X^2-1) ∣ (4*t^2-25).natAbs := by
  have hp : 1<X^2 := by nlinarith
  have a := Nat.gcd_dvd_left (U*W) (X^2-1)
  have b := Nat.gcd_dvd_right (U*W) (X^2-1)
  zify [hp.le] at eq me a b ex
  obtain ⟨t,h⟩ := parameter ex eq
  have p : (X:ℤ)^2-1≠0 := by exact sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have r := restriction ex p h (M:=↑U*↑W) (by linarith only [me]) a b
  refine ⟨t,h,?_⟩
  exact Int.natAbs_dvd_natAbs.mpr r

theorem triple {x y s R S U W : ℕ} (hx : 0<x) (left : y=x*U)
    (right : y+2=(x+2)*W) (ex : x+1=R*S) (ey : y+1=(x+1)*R^8)
    (gap : y-x=x*(x+1)*(x+2)*s) (lt : x<y) :
    ∃ t : ℤ, (R:ℤ)^4-S^4=t*((x:ℤ)*((x:ℤ)+2)) ∧
      (U*W).gcd (x*(x+2)) ∣ (4*t^2-25).natAbs := by
  have g : (x+1)^2-1=x*(x+2) := Nat.sub_eq_of_eq_add (by ring)
  have eq : R^8=1+s*((x+1)^2-1) := by
    rw [g]
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [ey,gap,Nat.sub_add_cancel lt.le]
  have m : U*W*((x+1)^2-1)+1=R^16*(x+1)^2 := by
    rw [g,show 16=8*2 by rfl,pow_mul]
    calc
      _ = (y+1)^2 := by
        have p := congrArg₂ (fun a b : ℕ => a*b) left right
        linarith only [p]
      _ = _ := by rw [ey];ring
  obtain ⟨t,h,u⟩ := parameter_bound (by omega) ex eq m
  rw [g] at u
  refine ⟨t,?_,u⟩
  push_cast at h
  linarith only [h]

end ErdosWoods.Three.Benelux.Regular
