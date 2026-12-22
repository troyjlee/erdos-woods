import SpectralRequest

/-!
# The second comparison supplies the requested order at every slot
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)

def coreLine := small (full (P:=P)) R.high

theorem core_on {x : X} (hx : x ∈ P.core) (i : ι) :
    R.coreLine x i = P.base x + R.H (P.site x) i := by
  rw [coreLine, small_first, ite_eq_left hx]

theorem core_off {x : X} (hx : x ∉ P.core) (i : ι) :
    R.coreLine x i = P.base x := by
  rw [coreLine, small_first, ite_eq_right hx, add_zero]

theorem marked_on {x : X} (hx : x ∈ P.core) (i : ι) :
    R.marked x i = P.base x + R.L (P.site x) i + if R.tag x i then Z else 0 := by
  simp [marked,hx,P.core_eq _ x hx]

theorem marked_off {x : X} (hx : x ∉ P.core) (i : ι) :
    R.marked x i = P.base x + P.D R.L x i := by simp [marked,hx]

theorem small_second : small R.coreLine R.marked = R.wanted := by
  funext x i
  rw [small,lo,wanted_at]
  by_cases hx : x ∈ P.core
  · rw [core_on _ hx,marked_on _ hx,ite_eq_left hx]
    have h₁ : R.L (P.site x) i ≤ R.H (P.site x) i := R.between _ _
    have h₂ := R.cap (P.site x) i
    change min _ _ = _ + (if R.tag x i then R.H (P.site x) i else R.L (P.site x) i)
    split <;> omega
  · rw [core_off _ hx,marked_off _ hx,ite_eq_right hx]
    omega

theorem large_second : large R.coreLine R.marked = R.second.trail.input := by
  funext x i
  rw [large,hi,Demand.initial]
  by_cases hx : x ∈ P.core
  · rw [core_on _ hx,marked_on _ hx,ite_eq_left hx]
    have h₁ : R.L (P.site x) i ≤ R.H (P.site x) i := R.between _ _
    have h₂ := R.cap (P.site x) i
    change max _ _ = _ + (if R.tag x i then R.excess (P.site x) i else R.H (P.site x) i)
    by_cases h : R.tag x i
    · rw [ite_eq_left h,ite_eq_left h,excess,ite_eq_left (R.active _ _ h)]
      omega
    · rw [ite_eq_right h,ite_eq_right h]
      omega
  · rw [core_off _ hx,marked_off _ hx,ite_eq_right hx]
    change max _ _ = _ + P.D R.L x i
    omega

theorem selected (x : X) (i : ι) :
    R.wanted x i = P.base x + if x ∈ P.core then
        (if R.tag x i then R.H (P.site x) i else R.L (P.site x) i) else 0 := R.wanted_at x i

#print axioms small_second
#print axioms large_second
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
