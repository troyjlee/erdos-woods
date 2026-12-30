import Three.BeneluxCenterTraceBound
import Three.BeneluxRegularSupport

/-! # The common endpoint divisor from the sum of the complementary factors -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine

private theorem restriction {D V B M H Z d : ℤ} (hi : 1<D) (prod : V*B=D^4)
    (sum : V+B=2*D^2+Z*(D-1)^2) (v : V=1+H*(D-1))
    (me : M*(D-1)+1=V^2*D) (dm : d∣M) (dt : d∣D-1) : d∣4*Z-25 := by
  have tn : D-1≠0 := by omega
  let K := D+1-H
  have ka : K*(D-1)=D^2-V := by unfold K;rw [v];ring
  have id : K^2=Z*V := by
    apply mul_right_cancel₀ (pow_ne_zero 2 tn)
    rw [←mul_pow,ka]
    linear_combination -prod + V*sum
  have m : M=V^2+(V+1)*H := by
    apply mul_right_cancel₀ tn
    linear_combination me+(V+1)*v
  have dv : d∣V-1 := by rw [v,add_sub_cancel_left];exact dvd_mul_of_dvd_right dt _
  have h : d∣2*H+1 := by
    have e := dvd_sub dm (dvd_mul_of_dvd_left dv (V+1+H))
    convert e using 1
    rw [m];ring
  have k : d∣2*K-5 := by
    convert dvd_sub (dvd_mul_of_dvd_right dt 2) h using 1
    unfold K;ring
  convert dvd_sub (dvd_mul_of_dvd_left k (2*K+5)) (dvd_mul_of_dvd_right dv (4*Z)) using 1
  linarith only [id]

theorem trace_divisor {x y V B U W H Z : ℕ} (hx : 0<x) (lt : x<y)
    (l : y=x*U) (r : y+2=(x+2)*W) (mid : y+1=(x+1)*V)
    (cap : (x+1)^9=(y+1)*B) (gap : y-x=x*(x+1)*(x+2)*H)
    (low : 16≤Z) (sum : V+B=2*(x+1)^4+Z*((x+1)^2-1)^2) :
    (U*W).gcd (x*(x+2)) ∣ 4*Z-25 := by
  let D := (x+1)^2
  let d := (U*W).gcd (x*(x+2))
  have hi : 1<D := by unfold D;nlinarith
  have t : D-1=x*(x+2) := by unfold D;exact Nat.sub_eq_of_eq_add (by ring)
  have prod : V*B=D^4 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    unfold D
    rw [←mul_assoc,←mid,←cap,←pow_mul,pow_succ' (x+1) 8]
  have v : V=1+H*(D-1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<x+1 by omega)
    rw [t]
    linarith only [mid,gap,Nat.sub_add_cancel lt.le]
  have me : U*W*(D-1)+1=V^2*D := by
    rw [t]
    have p := congrArg₂ (fun a b : ℕ => a*b) l r
    calc
      _ = (y+1)^2 := by linarith only [p]
      _ = _ := by rw [mid];unfold D;ring
  have dm : d∣U*W := Nat.gcd_dvd_left _ _
  have dt : d∣D-1 := by rw [t];exact Nat.gcd_dvd_right _ _
  have sm : V+B=2*D^2+Z*(D-1)^2 := by unfold D;rw [←pow_mul];exact sum
  change d ∣ 4*Z-25
  generalize U*W=M at me dm
  zify [hi.le,show 25≤4*Z by omega] at prod sm v me dm dt ⊢
  exact restriction (by omega) prod sm v me dm dt

#print axioms trace_divisor
end ErdosWoods.Three.Benelux.Dividing.Nine
