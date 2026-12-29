import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three fourth-power divisibilities

With centres X and Y let u,v,w be the three fourth-power quotients.
Put m = u+w−2v and T = w−u. In the integer 216T−144mX−5m²
both the leading term and the next term cancel. Since T and m
have the same parity, the first possible positive value is 16.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace ErdosWoods.Three.Benelux.Fourths

def poly (X Y : ℤ) : ℤ :=
  672*X^5*Y^3 - 560*X^6*Y^2 + 1440*X*Y^5 + 160*X^7*Y -
  1680*X^2*Y^4 - 20*X^8 + 1120*X^3*Y^3 - 1400*X^4*Y^2 +
  448*X^5*Y - 452*Y^4 - 1280*X*Y^3 + 1120*X^2*Y^2 + 432*Y^2

private theorem identity {X Y u v w : ℤ}
    (l : (X-1)^4 = (Y-1)*u) (c : X^4 = Y*v) (r : (X+1)^4 = (Y+1)*w) :
    let m := u+w-2*v
    let T := w-u
    (216*T-144*m*X-5*m^2)*(Y*(Y^2-1))^2 = poly X Y := by
  intro m T
  let D := Y*(Y^2-1)
  have U : u*D = (X-1)^4*Y*(Y+1) := by unfold D; rw [l]; ring
  have V : v*D = X^4*(Y^2-1) := by unfold D; rw [c]; ring
  have W : w*D = (X+1)^4*Y*(Y-1) := by unfold D; rw [r]; ring
  have M : m*D = (12*X^2+2)*Y^2 - 8*(X^3+X)*Y + 2*X^4 := by
    unfold m
    nlinarith only [U,V,W]
  have S : T*D = Y*(8*(X^3+X)*Y-2*(X^4+6*X^2+1)) := by
    unfold T
    nlinarith only [U,W]
  calc
    _ = (216*(T*D)-144*(m*D)*X)*D-5*(m*D)^2 := by unfold D; ring
    _ = _ := by rw [M,S]; unfold poly D; ring

private theorem tab : ∀ m : Fin 144, let v := (72*(m.val:ℤ)-5*(m.val:ℤ)^2)%144
    v = 0 ∨ 16 ≤ v := by decide +kernel

theorem gap {X m T : ℤ} (same : 2 ∣ T-m) (pos : 0 < 216*T-144*m*X-5*m^2) :
    16 ≤ 216*T-144*m*X-5*m^2 := by
  let q : Fin 144 := ⟨(m%144).toNat,by omega⟩
  have qm : (q.val:ℤ) ≡ m [ZMOD 144] := by
    change (↑(m%144).toNat : ℤ) %144 = m%144
    omega
  have h : 216*T-144*m*X-5*m^2 ≡ 72*m-5*m^2 [ZMOD 144] := by
    obtain ⟨t,e⟩ := same
    exact Int.modEq_iff_dvd.mpr ⟨m*X-m-3*t,by nlinarith only [e]⟩
  have eq := h.trans (((qm.mul_left 72).sub ((qm.pow 2).mul_left 5)).symm)
  change (216*T-144*m*X-5*m^2)%144 = (72*(q.val:ℤ)-5*(q.val:ℤ)^2)%144 at eq
  have check := tab q
  dsimp only at check
  rw [← eq] at check
  by_contra! low
  rw [Int.emod_eq_of_lt pos.le (by omega)] at check
  omega

/-- Exact integer certificate from the three fourth-power divisibilities. -/
theorem certificate {x y : ℕ} (a : y ∣ x^4) (b : y+1 ∣ (x+1)^4) (c : y+2 ∣ (x+2)^4) :
    let X := (x:ℤ)+1
    let Y := (y:ℤ)+1
    ∃ R : ℤ, (0 < R → 16 ≤ R) ∧ R*(Y*(Y^2-1))^2 = poly X Y := by
  intro X Y
  obtain ⟨u,l⟩ := a
  obtain ⟨v,m⟩ := b
  obtain ⟨w,r⟩ := c
  have L : (X-1)^4 = (Y-1)*u := by unfold X Y; simp only [add_sub_cancel_right]; exact_mod_cast l
  have C : X^4 = Y*v := by unfold X Y; exact_mod_cast m
  have H : (X+1)^4 = (Y+1)*w := by
    unfold X Y
    rw [add_assoc,add_assoc (y:ℤ)]
    norm_num
    exact_mod_cast r
  refine ⟨_,?_,identity L C H⟩
  apply gap
  exact ⟨(v:ℤ)-u,by ring⟩

#print axioms certificate
end ErdosWoods.Three.Benelux.Fourths
