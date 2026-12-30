import Three.BeneluxRegularDoubleHeight
import Three.BeneluxEvenNinth

/-! # The regular branch with odd center and a full multiplier divisible by four -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
namespace ErdosWoods.Three.Benelux.Regular

theorem double_half {x y R S s : ℕ} {t : ℤ} (hx : 0<x) (lt : x<y)
    (ex : x+1=R*S) (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s)
    (ox : (x+1)%2=1) (os : s%2=0)
    (eq : (R:ℤ)^4-S^4=t*(((x+1:ℕ):ℤ)^2-1)) : t%2=0 ∧ (s:ℤ)=t*R^4+((x+1:ℕ):ℤ)^2+1 ∧ (R:ℤ)%2=1 := by
  let X : ℤ := ((x+1:ℕ):ℤ)
  have c : X=(R:ℤ)*S := by unfold X;exact_mod_cast ex
  have u : R^8=1+s*(x*(x+2)) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1)
    linarith only [mid,gap,Nat.sub_add_cancel lt.le]
  have v : (R:ℤ)^8-1=s*(X^2-1) := by
    unfold X;zify at u;push_cast;linarith only [u]
  have z : X^2-1 ≠ 0 := by
    unfold X;push_cast;nlinarith
  have h : (s:ℤ)=t*R^4+X^2+1 := by
    apply mul_right_cancel₀ z
    rw [←v]
    change (R:ℤ)^4-S^4=t*(X^2-1) at eq
    linear_combination (R:ℤ)^4*eq - (X^3+X^2*(R*S)+X*(R*S)^2+(R*S)^3)*c
  have ro : (R:ℤ)%2=1 := by
    by_contra h
    have q := dvd_mul_of_dvd_left (by omega : 2∣R) S
    omega
  have xo : X%2=1 := by unfold X;omega
  have a : (t*(R:ℤ)^4+X^2+1)%2=0 := by rw [←h];omega
  have rr : (R:ℤ) ≡ 1 [ZMOD 2] := ro
  have xx : X ≡ 1 [ZMOD 2] := xo
  have j := (((rr.pow 4).mul_left t).add (xx.pow 2)).add_right 1
  rw [Int.ModEq,a] at j
  norm_num at j
  exact ⟨by omega,h,ro⟩

theorem double_jumps {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (ox : (x+1)%2=1) (os : s%2=0) :
    2^297<x+1 ∧ (¬y ∣ x^59) ∧ (¬y+2 ∣ (x+2)^59) ∧
      ¬(y ∣ x^118 ∧ y+2 ∣ (x+2)^118) := by
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,_,div⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  obtain ⟨o,_,_⟩ := double_half hx lt ex mid gap ox os e
  obtain ⟨p,lb,ub⟩ := double_height rp sp cop o (by rw [←ex];exact e)
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left rp 8]
  refine ⟨by rwa [ex],?_⟩
  exact of_small_divisor_odd (by decide : 0<58) hx vp l r mid div lb (by rw [←pow_mul];exact ub)

end ErdosWoods.Three.Benelux.Regular

namespace ErdosWoods.Three.Benelux.Shared
open Dividing.Nine

theorem odd_center_297 {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (ox : (x+1)%2=1) (os : s%2=0) :
    2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118) := by
  by_cases h : s%4=2
  · obtain ⟨g,_,a,b,c⟩ := odd_center_938 hx lt same l m r cap gap ox h
    refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by decide : 297≤938)) g,
      fun f => a (f.trans (pow_dvd_pow _ (by decide))),
      fun f => b (f.trans (pow_dvd_pow _ (by decide))),?_⟩
    rintro ⟨u,w⟩
    exact c ⟨u.trans (pow_dvd_pow _ (by decide)),w.trans (pow_dvd_pow _ (by decide))⟩
  obtain ⟨_,_,V,B,_,mid,c,_⟩ := Dividing.center_factors hx lt same l m r gap cap
  obtain ⟨u,eh⟩ := Nat.even_iff.mpr os
  have g : y-x=x*(x+1)*(x+2)*u := by rw [eh] at gap;linarith only [gap]
  rcases even_factors hx lt same l mid r gap ⟨u,eh⟩ c with
    ⟨R,S,rp,rs,xs,co,v,_⟩|⟨R,S,rp,rs,xs,co,_,v⟩|⟨dx,_⟩
  · exact Regular.double_jumps hx lt same l r xs co rp (by omega) (by rw [mid,v]) g ox (by omega)
  · exact Regular.double_jumps hx lt same l r (xs.trans (mul_comm _ _)) co.symm (by omega) rp
      (by rw [mid,v]) g ox (by omega)
  omega

/-- A center below the tall threshold in the even-multiplier case must be even.
The only lower-height possibility is the regular orbit through a multiple of sixty. -/
theorem even_multiplier_cases {x y s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (l : x∣y) (m : x+1∣y+1) (r : x+2∣y+2) (cap : y+1∣(x+1)^9)
    (gap : 2*(y-x)=x*(x+1)*(x+2)*s) (os : s%2=0) :
    (60∣x+1 ∧ 2^105≤x+1 ∧ (¬y∣x^33) ∧ (¬y+2∣(x+2)^33) ∧ ¬(y∣x^66 ∧ y+2∣(x+2)^66)) ∨
    (2^297<x+1 ∧ (¬y∣x^59) ∧ (¬y+2∣(x+2)^59) ∧ ¬(y∣x^118 ∧ y+2∣(x+2)^118)) := by
  by_cases e : 2∣x+1
  · by_cases q : 60∣x+1
    · obtain ⟨g,_,h⟩ := even_center_ninth hx lt same l m r e cap
      exact .inl ⟨q,g,h⟩
    obtain ⟨_,g,a,b,c⟩ := even_center_799 hx lt same l m r e cap q
    refine .inr ⟨(Nat.pow_le_pow_right (by decide) (by decide : 297≤799)).trans_lt g,
      fun f => a (f.trans (pow_dvd_pow _ (by decide))),
      fun f => b (f.trans (pow_dvd_pow _ (by decide))),?_⟩
    rintro ⟨u,w⟩
    exact c ⟨u.trans (pow_dvd_pow _ (by decide)),w.trans (pow_dvd_pow _ (by decide))⟩
  exact .inr (odd_center_297 hx lt same l m r cap gap (by omega) os)

#print axioms odd_center_297
#print axioms even_multiplier_cases
end ErdosWoods.Three.Benelux.Shared
