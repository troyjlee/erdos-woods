import Three.BeneluxRegularOddHeight
import Three.BeneluxRegularSixtySix

/-! # The regular branch with odd center and odd half multiplier -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
namespace ErdosWoods.Three.Benelux.Regular

theorem odd_half {x y R S s : ℕ} {t : ℤ} (hx : 0<x) (lt : x<y)
    (ex : x+1=R*S) (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s)
    (ox : (x+1)%2=1) (os : s%2=1)
    (eq : (R:ℤ)^4-S^4=t*(((x+1:ℕ):ℤ)^2-1)) : t%2=1 ∧ (s:ℤ)=t*R^4+((x+1:ℕ):ℤ)^2+1 ∧ (R:ℤ)%2=1 := by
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
  have a : (t*(R:ℤ)^4+X^2+1)%2=1 := by rw [←h];omega
  have rr : (R:ℤ) ≡ 1 [ZMOD 2] := ro
  have xx : X ≡ 1 [ZMOD 2] := xo
  have j := (((rr.pow 4).mul_left t).add (xx.pow 2)).add_right 1
  rw [Int.ModEq,a] at j
  norm_num at j
  exact ⟨by omega,h,ro⟩

theorem odd_jumps {x y R S s : ℕ} (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (left : x∣y) (right : x+2∣y+2)
    (ex : x+1=R*S) (cop : R.Coprime S) (rp : 1<R) (sp : 1<S)
    (mid : y+1=(x+1)*R^8) (gap : y-x=x*(x+1)*(x+2)*s) (ox : (x+1)%2=1) (os : s%2=1) :
    2^938<x+1 ∧ (x+1)^2 ≡ 1 [MOD 5] ∧ (¬y ∣ x^215) ∧ (¬y+2 ∣ (x+2)^215) ∧
      ¬(y ∣ x^430 ∧ y+2 ∣ (x+2)^430) := by
  obtain ⟨U,l⟩ := left
  obtain ⟨W,r⟩ := right
  obtain ⟨t,e,rad,div⟩ := support hx lt same l r ex mid rfl gap
  have id : ((x+1:ℕ):ℤ)^2-1=(x:ℤ)*(x+2) := by push_cast;ring
  rw [←id] at e
  obtain ⟨o,_,_⟩ := odd_half hx lt ex mid gap ox os e
  have me : U*W*(x*(x+2))+1=R^16*(x+1)^2 := by
    rw [show 16=8*2 by rfl,pow_mul]
    calc
      _ = (y+1)^2 := by
        have p := congrArg₂ (fun a b : ℕ => a*b) l r
        linarith only [p]
      _ = _ := by rw [mid];ring
  have res := odd_height (M:=U*W) rp sp cop (ex ▸ ox) o (by rwa [←ex])
    (by rw [←ex,id];zify at me;push_cast;linarith only [me]) (by
      intro p h
      have d : p∣x*(x+2) := (Finset.dvd_prod_of_mem (fun q : ℕ => q) h).trans
        (rad.trans (Nat.gcd_dvd_right _ _))
      rw [←ex,id]
      exact_mod_cast d)
  rw [←ex] at res
  obtain ⟨_,big,lb,ub,mod5,_⟩ := res
  have vp : 1<R^8 := by nlinarith only [Nat.pow_le_pow_left rp 8]
  refine ⟨big,Int.natCast_modEq_iff.mp (by push_cast;simpa using mod5),?_⟩
  exact of_small_divisor_odd (by decide : 0<214) hx vp l r mid div lb (by rw [←pow_mul];exact ub)

#print axioms odd_jumps
end ErdosWoods.Three.Benelux.Regular
