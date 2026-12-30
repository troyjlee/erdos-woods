import Three.BeneluxCenterNine
import Three.BeneluxNineBound

/-!
# A two-sided estimate for the ninth-power case

Both V = Y/X and W = X⁹/Y have the form 1+s(X²−1)/2 with
possibly different multipliers. Applying the same lower bound to
both gives a window on the size of Y.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

private theorem tenth {X V s : ℕ} (high : 1000≤X) (lo : 74≤s)
    (eq : 2*V=2+s*(X^2-1)) (dv : V ∣ X^8) : X^4<4*s^3 ∧ X^10<33*V^3 := by
  have bound := Nine.height high lo eq dv
  have cmp : 100*s*X^2≤201*V := by
    have g : 201≤X^2 := by nlinarith only [high]
    linarith only [eq,Nat.mul_le_mul_left s g,
      congrArg (fun u : ℕ => s*u) (Nat.sub_add_cancel (show 1≤X^2 by omega))]
  have xp : 0<X := by omega
  exact ⟨bound,by linarith only [Nat.pow_le_pow_left cmp 3,
    Nat.mul_lt_mul_of_pos_right bound (show 0<X^6 by positivity),Nat.zero_le (V^3)]⟩

theorem center_factors {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    1000≤x+1 ∧ 74≤s ∧ ∃ V W t : ℕ, y+1=(x+1)*V ∧ (x+1)^9=(y+1)*W ∧
      V*W=(x+1)^8 ∧ 2*V=2+s*((x+1)^2-1) ∧ 74≤t ∧ 2*W=2+t*((x+1)^2-1) := by
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have high : 1000≤X := by
    have := dividing_start hx lt same l m r
    unfold X;omega
  obtain ⟨s',low,e⟩ := dividing_gap_1155 (by omega) lt same l m r
  have lo : 74≤s := by
    have : s=s' := Nat.eq_of_mul_eq_mul_left (by positivity) (gap.symm.trans e)
    omega
  obtain ⟨W,hw⟩ := cap
  obtain ⟨V,hv⟩ := m
  change X^9=Y*W at hw
  change Y=X*V at hv
  have prod : V*W=X^8 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [←mul_assoc,←hv,←hw,pow_succ' X 8]
  have v : 2*V=2+s*(X^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [show X^2-1=x*(x+2) by unfold X;exact Nat.sub_eq_of_eq_add (by ring)]
    unfold X Y at *
    linarith only [hv,gap,Nat.sub_add_cancel lt.le]
  have ind (i : ℕ) : X^i≠Y := by
    simpa only [pow_one] using centre_ne hx lt same (m:=i) (n:=1) (.inr (by decide))
  have wp : 1<W := by
    have po : 0<W := Nat.pos_of_mul_pos_left (hw ▸ (by positivity : 0<X^9))
    by_contra! h
    exact ind 9 (by rw [hw,show W=1 by omega,mul_one])
  have ne : W≠X^2 := by
    intro t
    apply ind 7
    apply Nat.eq_of_mul_eq_mul_right (show 0<X^2 by positivity)
    rw [←pow_add,show 7+2=9 by decide,hw,t]
  obtain ⟨t,tl,w⟩ := ninth_complement high wp ne v prod
  exact ⟨high,lo,V,W,t,hv,hw,prod,v,tl,w⟩

theorem center_window {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (cap : y+1 ∣ (x+1)^9) :
    (x+1)^4 < 4*s^3 ∧ (x+1)^13 < 33*(y+1)^3 ∧ (y+1)^3 < 33*(x+1)^17 := by
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  obtain ⟨high,lo,V,W,t,hv,hw,prod,v,tl,w⟩ := center_factors hx lt same l m r gap cap
  change Y=X*V at hv
  change X^9=Y*W at hw
  change 2*V=2+s*(X^2-1) at v
  change 2*W=2+t*(X^2-1) at w
  change 1000≤X at high
  obtain ⟨b,d⟩ := tenth high lo v ⟨W,prod.symm⟩
  have f := (tenth high tl w ⟨V,prod.symm.trans (mul_comm _ _)⟩).2
  change X^4 < 4*s^3 ∧ X^13 < 33*Y^3 ∧ Y^3 < 33*X^17
  refine ⟨b,?_,?_⟩
  · rw [hv]
    linarith only [Nat.mul_lt_mul_of_pos_left d (show 0<X^3 by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0≤X^10 by omega)
  linarith only [Nat.mul_lt_mul_of_pos_right f (show 0<Y^3 by positivity),
    congrArg (fun u : ℕ => u^3) hw]

#print axioms center_window
end ErdosWoods.Three.Benelux.Dividing
