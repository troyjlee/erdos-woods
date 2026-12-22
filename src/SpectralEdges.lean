import SpectralRealize

/-!
# Alignment of all three sinks on the core

The main sink and the second excess sink use the same labels on
the varying sites. On fixed sites both endpoints agree, so either
label can be used to align an edge.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)

variable {x y : X}

def Edges (c : X → X → ℝ) : Prop :=
  ∀ x ∈ P.core, ∀ y ∈ P.core, c x y + c y x ≠ 0 → R.Same x y

theorem align (h : R.Same x y) (U : P.Demand)
    (labels : U.takeHigh = R.tag)
    (fixed : ∀ y i, ¬R.varies y i → U.H y i = U.L y i) : U.trail.Aligned x y := by
  intro i
  change (U.pick x i = U.H (P.site x) i ∧ U.pick y i = U.H (P.site y) i) ∨
    (U.pick x i = U.L (P.site x) i ∧ U.pick y i = U.L (P.site y) i)
  unfold Demand.pick
  rw [labels]
  by_cases hx : R.tag x i
  · left
    rw [ite_eq_left hx]
    refine ⟨rfl,?_⟩
    split
    · rfl
    next hy => exact (fixed _ _ (fun hv => hy ((h i (R.active _ _ hx) hv).mp hx))).symm
  · by_cases hy : R.tag y i
    · left
      rw [ite_eq_right hx,ite_eq_left hy]
      exact ⟨(fixed _ _ (fun hv => hx ((h i hv (R.active _ _ hy)).mpr hy))).symm,rfl⟩
    · right
      rw [ite_eq_right hx,ite_eq_right hy]
      exact ⟨rfl,rfl⟩

theorem main_align (h : R.Same x y) : R.main.trail.Aligned x y :=
  R.align h _ rfl R.fixed

theorem second_align (h : R.Same x y) : R.second.trail.Aligned x y :=
  R.align h _ rfl fun _ _ hv => ite_eq_right hv

theorem first_align (x y : X) : R.first.trail.Aligned x y := by
  intro i
  right
  change R.first.pick x i = Z ∧ R.first.pick y i = Z
  constructor <;> unfold Demand.pick <;> split <;> rfl

variable [Fintype X] [Fintype ι] (c : X → X → ℝ)

def overhead (P : Extension X Y ι K d Z) :=
  Fintype.card ι * ((↑(2*Z : ℕ):ℝ) * Cost.exterior c P.core P.W)

variable (E) in
theorem pay (U : P.Demand)
    (h : ∀ x ∈ P.core, ∀ y ∈ P.core, c x y + c y x ≠ 0 → U.trail.Aligned x y) :
    tally U.trail.input (Cost.form c) +
        (sink E U.trail.input U.trail.packet (2*K)).inputs (Cost.form c) ≤
    (sink E U.trail.input U.trail.packet (2*K)).outputs (Cost.form c) + overhead c P :=
  Cost.sink_bound E c U.trail (fun x _ i => U.cap (P.site x) i) h
    (fun y hy j _ i => U.exterior y hy j i)

variable (E) in
theorem absorb_cost (h : R.Edges c) :
    tally R.wanted (Cost.form c) + (R.absorb E).inputs (Cost.form c) ≤
      (R.absorb E).outputs (Cost.form c) + overhead c P :=
  pay E c R.main fun x hx y hy e => R.main_align (h x hx y hy e)

#print axioms absorb_cost
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
