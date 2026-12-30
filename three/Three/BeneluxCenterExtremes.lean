import Three.BeneluxCenterMissing
import Three.BeneluxCenterProfile

/-!
# Both extreme exponents occur under an even multiplier

For Y dividing X⁹, factor X⁸ into V = Y/X and W = X⁹/Y.
Neither is divisible by X. At an even multiplier the Vieta descent
gives a prime missing from V and a prime missing from W.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

theorem center_extremes {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (cap : y+1 ∣ (x+1)^9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x+1 ∧ q ∣ x+1 ∧
      (y+1).factorization p=9*(x+1).factorization p ∧
      (y+1).factorization q=(x+1).factorization q := by
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have nv := Dividing.center_eight hx lt same l m r
  have nw : ¬ X^2∣Y := fun e => Dividing.center_nine_of_square hx lt same l m r e cap
  obtain ⟨h,eh⟩ := even
  obtain ⟨W,hw⟩ := cap
  obtain ⟨V,hv⟩ := m
  change X^9=Y*W at hw
  change Y=X*V at hv
  have prod : V*W=X^8 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [←mul_assoc,←hv,←hw,pow_succ' X 8]
  have dv : ¬ X ∣ V := by
    intro e
    apply nw
    rw [hv,sq]
    exact mul_dvd_mul (dvd_refl X) e
  have dw : ¬ X ∣ W := by
    rintro ⟨d,hd⟩
    apply nv
    change Y ∣ X^8
    refine ⟨d,?_⟩
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [←pow_succ',hw,hd,mul_left_comm]
  have v : V = 1+h*(X^2-1) := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [show X^2-1=x*(x+2) by unfold X;exact Nat.sub_eq_of_eq_add (by ring)]
    rw [eh] at gap
    unfold X Y at *
    linarith only [hv,gap,Nat.sub_add_cancel lt.le]
  obtain ⟨⟨q,hq,dq,gq⟩,⟨p,hp,dp,gp⟩⟩ := Dividing.missing_both xp prod dv dw v
  have wp : 0<W := Nat.pos_of_mul_pos_left (hw ▸ (by positivity : 0<X^9))
  have vp : 0<V := Nat.pos_of_mul_pos_left (hv ▸ yp)
  have high : Y.factorization p=9*X.factorization p := by
    have e := congrArg (fun n : ℕ => n.factorization p) hw
    rw [Nat.factorization_pow,Nat.factorization_mul yp.ne' wp.ne',Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd gp,add_zero] at e
    exact e.symm
  have low : Y.factorization q=X.factorization q := by
    rw [hv,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd gq,add_zero]
  have ne : p≠q := by
    rintro rfl
    have := hp.factorization_pos_of_dvd xp.ne' dp
    omega
  exact ⟨p,q,hp,hq,ne,dp,dq,high,low⟩

#print axioms center_extremes
end ErdosWoods.Three.Benelux.Shared
