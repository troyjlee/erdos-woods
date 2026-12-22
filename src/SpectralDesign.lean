import SpectralSignedBill

/-!
# Compatibility between a clipping schedule and its scalar requests

The center and order coefficient of each component must factor
through the side and core interval. A class can single out a label
on its varying sites. Along each interacting pair of varying sites
the two labels must agree.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration.Clip
open Finset Matrix
open ErdosWoods.Comparison.Orders.Symmetric (Rows J q rank)
open scoped Classical
variable {X G I : Type} {m h k d n : ℕ}
variable {Y : Type} {K Z : ℕ} {S : Schedule X G I m}
  {P : Extension X Y (Rows (2*m)) K d Z} {c : X → X → ℝ}

structure Design (S : Schedule X G I m) (P : Extension X Y (Rows (2*m)) K d Z) where
  center : G → Y → ℕ
  weight : G → Y → ℕ
  mask : I → Y → Prop
  enough : ∀ g y, weight g y*m ≤ center g y
  cap : ∀ g y, center g y + weight g y*m ≤ Z
  base : S.base = P.base
  mean : ∀ x ∈ P.core, S.mean x = center (S.group x) (P.site x)
  rate : ∀ x ∈ P.core, S.rate x = weight (S.group x) (P.site x)
  outside : ∀ x ∉ P.core, S.mean x = 0 ∧ S.rate x = 0
  roof : ∀ x, S.roof x = if x ∈ P.core then Z else 0
  sees : ∀ x ∈ P.core, mask (S.tag x) (P.site x)

namespace Design
variable (D : Design S P) (r : I)

def Compatible (c : X → X → ℝ) :=
  ∀ x ∈ P.core, ∀ z ∈ P.core, c x z + c z x ≠ 0 →
    ∀ r, D.mask r (P.site x) → D.mask r (P.site z) → (S.tag x = r ↔ S.tag z = r)

def lo (h : ℕ) (y : Y) := D.center (S.owner r) y - D.weight (S.owner r) y*h
def hi (k : ℕ) (y : Y) := D.center (S.owner r) y + D.weight (S.owner r) y*k

def localLevel (h k : ℕ) (y : Y) (i : Rows (2*m)) :=
  level (D.center (S.owner r) y) (D.weight (S.owner r) y) h k i

theorem down_cap (hk : k ≤ m) (y : Y) : D.hi r k y ≤ Z :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _).trans (D.cap _ _)

theorem up_cap (h l : ℕ) (y : Y) (i : Rows (2*m)) : D.localLevel r h l y i ≤ Z :=
  (ceiling ..).trans (D.cap _ _)

def appears (_D : Design S P) (r : I) (x : X) := x ∈ P.core ∧ S.tag x = r

theorem active {x : X} (hx : D.appears r x) : D.mask r (P.site x) :=
  hx.2 ▸ D.sees x hx.1

def rise (h l : ℕ) : P.Request where
  H y i := if D.mask r y then D.localLevel r l h y i else D.lo r h y
  L y _ := D.lo r h y
  between y i := by
    dsimp only
    by_cases e : D.mask r y
    · rw [ite_eq_left e]
      exact (stage_bounds _ _ _ _ i).1
    · rw [ite_eq_right e]
  cap y i := by
    split
    · exact D.up_cap r l h y i
    · exact (Nat.sub_le _ _).trans ((Nat.le_add_right _ _).trans (D.cap _ _))
  varies y _ := D.mask r y
  tag x _ := D.appears r x
  fixed y _ hn := ite_eq_right hn
  active _ _ hx := D.active r hx

def fall (hk : k ≤ m) (l : ℕ) : P.Request where
  H y _ := D.hi r k y
  L y i := if D.mask r y then D.localLevel r k l y i else D.hi r k y
  between y i := by
    dsimp only
    by_cases e : D.mask r y
    · rw [ite_eq_left e]
      exact (stage_bounds _ _ _ _ i).2
    · rw [ite_eq_right e]
  cap y _ := D.down_cap r hk y
  varies y _ := D.mask r y
  tag x _ := D.mask r (P.site x) ∧ ¬D.appears r x
  fixed _ _ hn := (ite_eq_right hn).symm
  active _ _ hx := hx.1

#print axioms rise
#print axioms fall
end Design
end ErdosWoods.Comparison.Orders.Filtration.Clip
