import SpectralMeanMoment

/-!
# The selected automorphism and band pairs of a binary leaf
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration Cascade
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  (u : Board E F → ℕ) {c : ℝ} (hc : 0 < c)
namespace Active

abbrev Slots := {x : Board E F // u x = 1}
def label (i : Slots u) := i.val.1
def bands (i : Slots u) := i.val.2.val.scale c hc

theorem separated : Separated (label u) (bands u hc) := by
  intro i j he w hi hj
  apply Subtype.ext
  refine Prod.ext he (Subtype.ext ?_)
  by_contra e
  exact Set.disjoint_left.mp (F.cells.apart _ i.val.2.property _ j.val.2.property e)
    ((Band.mem_scale _ _ hc).mp hi) ((Band.mem_scale _ _ hc).mp hj)

theorem selected {M : Type} [AddCommMonoid M] (f : Board E F → M) :
    (∑ i : Slots u, f i.val) = ∑ x, if u x = 1 then f x else 0 := by
  rw [←sum_filter]
  exact (sum_subtype _ (fun x => by simp) f).symm

variable (hu : ∀ x, u x ≤ 1)
include hu

theorem weighted (f : Board E F → ℝ) :
    (∑ i : Slots u, f i.val) = ∑ x, (u x:ℝ) * f x := by
  rw [selected]
  refine sum_congr rfl fun x _ => ?_
  rcases (by have := hu x; omega : u x = 0 ∨ u x = 1) with h|h <;> simp [h]

theorem length :
    Axis.total (bands u hc) = boardMass F (Function.curry u) / c := by
  simp only [Axis.total,bands,Band.width_scale,←sum_div]
  rw [weighted u hu (fun x => x.2.val.width),Fintype.sum_prod_type]
  rfl

theorem pair (f : Board E F → Board E F → ℝ) :
    (∑ i : Slots u, ∑ j : Slots u, f i.val j.val) =
      ∑ x, ∑ y, f x y * ((u x:ℝ) * (u y:ℝ)) := by
  rw [weighted u hu (fun x => ∑ j : Slots u, f x j.val)]
  refine sum_congr rfl fun x _ => ?_
  rw [weighted u hu (f x),mul_sum]
  exact sum_congr rfl fun y _ => by ring

#print axioms length
end Active

end ErdosWoods.Comparison.Orders.Radicals
