import Three.BeneluxEndsClash

/-!
# A simultaneous obstruction with no cap on the center

If both larger endpoints divide eighth powers, remove a factor of
each smaller endpoint. Reduce the remaining seventh powers at 0 and
−1 and use signed coordinates X and −X.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace ErdosWoods.Three.Benelux.Dividing.Ends

def factor (z s : ℤ) := 2+s*z*(z+1)

def quotient (z : ℤ) := z^5-8*z^4+29*z^3-64*z^2+99*z-120

def num (z s : ℤ) := 4*quotient z - 2*s*(127*z-1)

private theorem reduce {z s b : ℤ} (e : 2*(z-1)^7 = factor z s*b) :
    ∃ t : ℤ, t*factor z s=num z s := by
  refine ⟨2*quotient z-s*b,?_⟩
  unfold num quotient
  unfold factor at e ⊢
  linarith only [congrArg (fun a : ℤ => s*a) e]

private theorem size {X s v : ℤ} (high : 1000≤X) (lo : 1155≤s)
    (b : v*factor X s=num X s) : 10*s≤(X^2)^2 := by
  have px : 0<X := by omega
  have ps : 0<s := by omega
  have pos : 0<factor X s := by unfold factor;positivity
  by_contra! bad
  have limits : -factor X s<num X s ∧ num X s<0 := by
    let u := 10*s-X^4
    let w := X-1000
    have pu : 0≤u := by unfold u;linarith only [bad]
    have pw : 0≤w := by unfold w;omega
    have n : 10*num X s=40*quotient X-2*(u+X^4)*(127*X-1) := by
      unfold num u;ring
    have f : 10*factor X s=20+(u+X^4)*X*(X+1) := by unfold u factor;ring
    have l : 0<40*quotient X-2*(u+X^4)*(127*X-1)+20+(u+X^4)*X*(X+1) := by
      unfold quotient
      rw [show X=w+1000 by unfold w;ring]
      ring_nf;positivity
    have r : 0<2*(u+X^4)*(127*X-1)-40*quotient X := by
      unfold quotient
      rw [show X=w+1000 by unfold w;ring]
      ring_nf;positivity
    constructor <;> linarith only [n,f,l,r]
  have vn : v<0 := neg_of_mul_neg_left (b.trans_lt limits.2) pos.le
  linarith only [limits.1,b,mul_le_mul_of_nonneg_right (show v≤-1 by omega) pos.le]

theorem no_pair {X s : ℤ} (high : 1000≤X) (lo : 1155≤s) :
    ¬ (2+s*X*(X+1) ∣ 2*(X-1)^7 ∧ 2+s*X*(X-1) ∣ 2*(X+1)^7) := by
  rintro ⟨⟨a,l⟩,⟨b,r⟩⟩
  obtain ⟨u,p⟩ := reduce (z:=X) (s:=s) (b:=a) l
  obtain ⟨v,q⟩ := reduce (z:=-X) (s:=s) (b:=-b) (by unfold factor;linarith only [r])
  have cap := size high lo p
  let S := u+v
  let F := (3*X^2+80)*S+27*X*(u-v)+12180
  apply clash (Z:=X^2) (S:=S) (F:=F) (by nlinarith) lo cap
  · have e := congrArg (fun t : ℤ => t*factor (-X) s) p
    have f := congrArg (fun t : ℤ => t*factor X s) q
    unfold factor num quotient at e f
    unfold S den sumNum
    linarith only [e,f]
  have e := congrArg (fun t : ℤ => (3*X^2+80+27*X)*t*factor (-X) s) p
  have f := congrArg (fun t : ℤ => (3*X^2+80-27*X)*t*factor X s) q
  unfold factor num quotient at e f
  unfold F S den weighted
  linarith only [e,f]

#print axioms no_pair
end ErdosWoods.Three.Benelux.Dividing.Ends
