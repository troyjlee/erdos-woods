import SpectralExtension

/-!
# A high or low scalar request on a core of frequency slots

The mask may depend on the automorphism within each side. Where
the side is fixed, the two requested values agree and the mask is
zero. This allows one side of a comparison to be held fixed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension
variable {P : Extension X Y ι K d Z}

structure Request (P : Extension X Y ι K d Z) where
  H : Y → ι → ℕ
  L : Y → ι → ℕ
  between : L ≤ H
  cap : ∀ y i, H y i ≤ Z
  varies : Y → ι → Prop
  tag : X → ι → Prop
  fixed : ∀ y i, ¬varies y i → H y i = L y i
  active : ∀ x i, tag x i → varies (P.site x) i

namespace Request
variable (R : P.Request)

/-- Both varying sites on a nonzero edge choose the same label. -/
def Same (x y : X) : Prop :=
  ∀ i, R.varies (P.site x) i → R.varies (P.site y) i → (R.tag x i ↔ R.tag y i)

def main : P.Demand where
  H := R.H
  L := R.L
  B := 0
  takeHigh := R.tag
  below _ _ := Nat.zero_le _
  between := R.between
  cap y i := (R.cap y i).trans (by omega)

def first : P.Demand where
  H _ _ := Z
  L _ _ := Z
  B := R.H
  takeHigh _ _ := False
  below := R.cap
  between := le_rfl
  cap _ _ := by omega

def excess (y : Y) (i : ι) :=
  if R.varies y i then R.L y i + Z else R.H y i

def second : P.Demand where
  H := R.excess
  L := R.H
  B := R.L
  takeHigh := R.tag
  below := R.between
  between y i := by
    change R.H y i ≤ R.excess y i
    have := R.cap y i
    unfold excess
    split <;> omega
  cap y i := by
    have := R.cap y i
    have hl : R.L y i ≤ R.H y i := R.between y i
    unfold excess
    split <;> omega

def wanted := R.main.trail.input

def full (x : X) (_ : ι) := P.base x + if x ∈ P.core then Z else 0
def high (x : X) (i : ι) := P.base x + P.D R.H x i
def marked (x : X) (i : ι) :=
  P.base x + P.D R.L x i + if x ∈ P.core ∧ R.tag x i then Z else 0

theorem wanted_at (x : X) (i : ι) :
    R.wanted x i = P.base x + if x ∈ P.core then R.main.pick x i else 0 := by
  rw [wanted,Demand.initial]
  simp only [main,P.zero,Pi.zero_apply]

theorem small_first (x : X) (i : ι) :
    small (full (P:=P)) R.high x i =
    P.base x + if x ∈ P.core then R.H (P.site x) i else 0 := by
  unfold small lo full high
  by_cases hx : x ∈ P.core
  · simp only [P.core_eq _ x hx,hx,ite_true]
    have := R.cap (P.site x) i
    omega
  · simp only [hx,ite_false]
    omega

theorem large_first : large (full (P:=P)) R.high = R.first.trail.input := by
  funext x i
  rw [Demand.initial]
  have he : R.first.pick x i = Z := by unfold Demand.pick; split <;> rfl
  rw [he]
  simp only [large,hi,full,high,first]
  by_cases hx : x ∈ P.core
  · simp only [P.core_eq _ x hx,hx,ite_true]
    have := R.cap (P.site x) i
    omega
  · simp only [hx,ite_false]
    omega

#print axioms large_first
end Request
end Extension
end ErdosWoods.Comparison.Orders.Filtration
