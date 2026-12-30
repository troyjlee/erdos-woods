import Three.BeneluxEdgePairs
import Three.BeneluxEdgeRanges
import Three.BeneluxEdgeZero

/-!
# Seventh powers at one endpoint

Use the signed center u = ±(x+1). Reducing (u−1)⁶ modulo u(u+1)
leaves 1−63u. Taking successive integer remainders gives four
quantities t, D, F, G. The two linear identities and the quadratic
below allow the elimination of all but two remainders at a time.

In addition to the zero first remainder and a cofactor divisible
by u−1, there is one exceptional signed center, u = −1007.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private theorem exception {u s t F D G : ℤ}
    (hi : 1000 ≤ |u|) (h : F= -8 ∧ D= -203) (g : G=63*F-D)
    (a : G*(u+1)=64*F+126*t-14076)
    (b : 8*u^2-(64+F*t)*u+2*t^2-228*t+240+2*D=0)
    (fu : F*u=2*s+2*t-228) : u= -1007 ∧ s=1623 := by
  obtain ⟨rfl,rfl⟩ := h
  subst G
  have e : (u+1007)*(u-1)=0 := by
    have t' : 126*t= -301*u+14287 := by linarith only [a]
    linarith only [b,congrArg (fun x : ℤ => x*x-(-504*u+14364)*x) t']
  rw [mul_eq_zero] at e
  rw [le_abs] at hi
  omega

private theorem remainders {u s t : ℤ} (hi : 1000 ≤ |u|) (lo : 1155 ≤ s) (tp : 0<t)
    (step : (s*t-4*u^2+32*u-120)*u*(u+1) = (126*u-2)*s-288*u-2*t+228) :
    t=62 ∨ u= -1007 ∧ s=1623 := by
  let D := s*t-4*u^2+32*u-120
  let F := 126*s-288-D*(u+1)
  let G := 63*F-D
  have df : D*(u+1)=126*s-288-F := by unfold F; ring
  have fu : F*u=2*s+2*t-228 := by
    unfold F D
    linarith only [step]
  have a : G*(u+1)=64*F+126*t-14076 := by
    unfold G
    linarith only [df,fu]
  have b : 8*u^2-(64+F*t)*u+2*t^2-228*t+240+2*D=0 := by
    unfold D
    linarith only [congrArg (fun z => z*t) fu]
  have gn : G ≠ 0 := by
    intro zero
    have dd : D=63*F := (sub_eq_zero.mp zero).symm
    exact zeroG (F:=F) hi tp (by omega) (by rw [zero,zero_mul] at a;omega)
      (by linarith only [b,dd])
  obtain ⟨big,sign,cases⟩ := ranges hi lo tp (show D=_ from rfl) df fu a
  rcases cases with fd|fg|tg
  · exact .inr (exception hi (checkedFD hi (fd_pass big sign fd) rfl a b) rfl a b fu)
  · exact .inr (exception hi (checkedFD hi (fg_pass big rfl gn fg) rfl a b) rfl a b fu)
  exact .inl (checkedTG hi (tg_pass tp gn tg) rfl a b)

theorem seventh {u s B : ℤ} (hi : 1000 ≤ |u|) (lo : 1155 ≤ s) (pos : 0<B)
    (eq : 2*(u-1)^6=(2+s*(u*(u+1)))*B) :
    B=1-63*u ∨ (u-1) ∣ B ∨ u= -1007 ∧ s=1623 := by
  let t := 2*(u^4-7*u^3+22*u^2-42*u+57)-s*B
  have carry : 2*B=2-126*u+t*(u*(u+1)) := by
    unfold t
    linarith only [eq]
  rcases lt_trichotomy t 0 with neg|zero|tp
  · have ut : 0 ≤ u*(u+1) := by
      rw [le_abs] at hi
      rcases hi with h|h <;> nlinarith
    have e := mul_le_mul_of_nonneg_right (by omega : t≤ -1) ut
    rw [le_abs] at hi
    rcases hi with h|h <;> exfalso <;>
      nlinarith only [h,e,carry,pos,sq_nonneg (u-1000),sq_nonneg (u+1000)]
  · rw [zero,zero_mul] at carry
    exact .inl (by omega)
  have step : (s*t-4*u^2+32*u-120)*u*(u+1) = (126*u-2)*s-288*u-2*t+228 := by
    have h : 2*(u^4-7*u^3+22*u^2-42*u+57)=t+s*B := by unfold t;ring
    linarith only [h,congrArg (fun z => z*s) carry]
  rcases remainders hi lo tp step with hit|exc
  · exact .inr (.inl ⟨31*u-1,by rw [hit] at carry;linarith only [carry]⟩)
  exact .inr (.inr exc)

#print axioms seventh
end ErdosWoods.Three.Benelux.Dividing.Edge
