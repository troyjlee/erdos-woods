import Three.BeneluxCenterClassify
import Three.BeneluxCenterExtremes
import Three.BeneluxOrbitEven

/-! # Complementary factors and parity at the center of a dividing triple -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Nine

theorem alternatives {X V W h : ℕ} (xp : 1<X) (vp : 1<V) (wp : 1<W)
    (prod : V*W=X^8) (nv : ¬X∣V) (nw : ¬X∣W) (v : V=1+h*(X^2-1)) :
    Split X V W ∨ Split X W V ∨ Trace X V W ∨ Trace X W V := by
  zify [show 1≤X^2 by nlinarith] at v
  rcases lt_trichotomy V W with l|e|g
  · rcases classify xp vp l prod nv v with reg|tr
    · exact .inl reg
    exact .inr (.inr (.inl tr))
  · have eq : V=X^4 := by
      apply (Nat.pow_left_inj (by decide : 2≠0)).mp
      rw [←pow_mul,sq V,←prod,e]
    exact (nv (eq.symm ▸ dvd_pow_self X (by decide : 4≠0))).elim
  let D := (X:ℤ)^2
  have w : (W:ℤ)=1+(D^3+D^2+D+1-h*(W:ℤ))*(D-1) := by
    have pr : (V:ℤ)*W=D^4 := by unfold D;rw [←pow_mul];exact_mod_cast prod
    change (V:ℤ)=1+h*(D-1) at v
    linarith only [pr,congrArg (fun u : ℤ => u*W) v]
  rcases classify xp wp g ((mul_comm _ _).trans prod) nw w with reg|tr
  · exact .inr (.inl reg)
  exact .inr (.inr (.inr tr))

theorem Trace.even {X V W : ℕ} (tr : Trace X V W) : 2∣X ∧ 2∣V ∧ 2∣W := by
  obtain ⟨R,S,Z,B,_,_,_,x,_,_,ev,s,_,_,v,w,_⟩ := tr
  rw [x,v,w]
  exact ⟨dvd_mul_of_dvd_right (Nat.prime_two.dvd_of_dvd_pow
    (show 2∣S^2 by rw [s];exact dvd_mul_of_dvd_left ev _)) _,
    dvd_mul_of_dvd_left ev _,dvd_mul_of_dvd_left (dvd_pow ev (by decide)) _⟩

end ErdosWoods.Three.Benelux.Dividing.Nine

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

private theorem trace_eight {x y V : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (m : y+1=(x+1)*V) (ex : 2∣x+1) (ev : 2∣V) : 8∣x+1 := by
  have a := triple_mod_eight hx (hx.trans lt) same
  have k : 8∣y-x := by omega
  have h : 8∣(x+1)*(V-1) := by
    have u : (x+1)*(V-1)=y-x := by rw [Nat.mul_sub,←m,mul_one];omega
    rwa [u]
  have vp : 0<V := Nat.pos_of_mul_pos_left (m ▸ (by omega : 0<y+1))
  have co : Nat.Coprime (2^3) (V-1) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega)))
  exact co.dvd_of_dvd_mul_right h

theorem even_factors {x y s V B : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x ∣ y) (mv : y+1=(x+1)*V) (r : x+2 ∣ y+2)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (even : Even s) (c : (x+1)^9=(y+1)*B) :
    Split (x+1) V B ∨ Split (x+1) B V ∨
    (8∣x+1 ∧ (Trace (x+1) V B ∨ Trace (x+1) B V)) := by
  have m : x+1 ∣ y+1 := ⟨V,mv⟩
  have cap : y+1 ∣ (x+1)^9 := ⟨B,c⟩
  let X := x+1
  let Y := y+1
  have xp : 0<X := by unfold X;omega
  have yp : 0<Y := by unfold Y;omega
  have nv := Dividing.center_eight hx lt same l m r
  have nw : ¬ X^2∣Y := fun e => Dividing.center_nine_of_square hx lt same l m r e cap
  obtain ⟨h,eh⟩ := even
  let W := B
  have hw := c
  have hv := mv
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
  have vp : 1<V := by
    by_contra! small
    have : Y≤X := by rw [hv];simpa using Nat.mul_le_mul_left X small
    unfold Y X at this
    omega
  have wp : 1<W := by
    have pos : 0<W := Nat.pos_of_mul_pos_left (hw ▸ (by positivity : 0<X^9))
    by_contra! small
    have neq : X^9≠Y := by
      simpa only [pow_one] using centre_ne hx lt same (m:=9) (n:=1) (.inr (by decide))
    exact neq (by rw [hw,show W=1 by omega,mul_one])
  rcases alternatives (by unfold X;omega) vp wp prod dv dw v with a|b|t|t
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr ⟨trace_eight hx lt same mv t.even.1 t.even.2.1,.inl t⟩)
  exact .inr (.inr ⟨trace_eight hx lt same mv t.even.1 t.even.2.2,.inr t⟩)

#print axioms even_factors
end ErdosWoods.Three.Benelux.Shared
