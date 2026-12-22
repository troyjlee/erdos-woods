import SpectralAvailability

/-!
# Lower and upper padding outside a component

A component may require either the least or the largest auxiliary
order outside it. One mask comparison suffices for each direction.
The tag is first restricted to the selected component.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)
variable (S : Set X) (up : Bool) {c : X → X → ℝ}

def trim : P.Request where
  H := R.H
  L := R.L
  between := R.between
  cap := R.cap
  varies := R.varies
  tag x i := x ∈ S ∧ R.tag x i
  fixed := R.fixed
  active x i h := R.active x i h.2

def highPad : P.Request where
  H _ _ := Z
  L := R.L
  between y i := (R.between _ _).trans (R.cap y i)
  cap _ _ := le_rfl
  varies _ _ := True
  tag x _ := x ∈ S
  fixed _ _ h := (h trivial).elim
  active _ _ _ := trivial

def lowPad : P.Request where
  H := R.L
  L := 0
  between _ _ := Nat.zero_le _
  cap y i := (R.between _ _).trans (R.cap y i)
  varies _ _ := True
  tag x _ := x ∉ S
  fixed _ _ h := (h trivial).elim
  active _ _ _ := trivial

def allHigh (P : Extension X Y ι K d Z) : P.Request where
  H _ _ := Z
  L _ _ := Z
  between := le_rfl
  cap _ _ := le_rfl
  varies _ _ := False
  tag _ _ := False
  fixed _ _ _ := rfl
  active _ _ h := h

theorem trim_edges (hs : ClosedUnder c S) (h : R.Edges c) : (R.trim S).Edges c := by
  intro x hx y hy e i hv hw
  exact and_congr (hs x y e) (h x hx y hy e i hv hw)

theorem high_edges (hs : ClosedUnder c S) : (R.highPad S).Edges c :=
  fun x _ y _ e _ _ _ => hs x y e

theorem low_edges (hs : ClosedUnder c S) : (R.lowPad S).Edges c :=
  fun x _ y _ e _ _ _ => not_congr (hs x y e)

theorem all_edges : (allHigh P).Edges c :=
  fun _ _ _ _ _ _ _ _ => Iff.rfl

def clipped (x : X) (i : ι) :=
  if x ∈ S then R.wanted x i else P.base x + if x ∈ P.core ∧ up then Z else 0

def strip (P : Extension X Y ι K d Z) (x : X) (_ : ι) := P.base x

def mask (P : Extension X Y ι K d Z) (S : Set X) (x : X) (_ : ι) :=
  P.base x + if x ∈ P.core ∧ x ∈ S then Z else 0

theorem mask_ok (i : ι) : P.Offered (fun x => mask P S x i) :=
  ⟨0,i,fun x => x ∈ S,fun _ _ => Nat.zero_le _,fun x => by simp [mask,P.zero]⟩

theorem strip_ok (i : ι) : P.Pairable (fun x => strip P x i) :=
  pairable_of_fixed ⟨0,i,fun _ => 0,fun _ _ => Nat.zero_le _,fun _ => Nat.zero_le _,
    fun _ _ => rfl,fun x => by simp [strip,P.zero]⟩ (fun _ _ _ _ h _ => h)

#print axioms trim_edges
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
