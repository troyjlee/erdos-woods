import SpectralMiddleRecover

/-!
# Two literal endpoint lists interpolate to a common shift on the original and extra letters
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset Matrix
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X}
  {t H : ℝ} {D : Type} [CommRing D] {U : Reading L E}
variable {V F G : Reading L E}
variable {R : Type} [Fintype R] {M T : Matrix R R D}
  {x y : R → X → D}
variable [LinearOrder R] {h : R → ℝ}

structure Endpoints (M T : Matrix R R D) (h : R → ℝ) (t H : ℝ)
    (x y : R → X → D) (F G : Reading L E) : Prop where
  sorted : Antitone h
  range : ∀ i, h i ∈ Set.Icc 0 H
  lower : T.IsLowerTriangular
  forward : ∀ i, applyRows M x i ∈ visible D F (t + h i)
  high : ∀ i, y i ∈ visible D F (t + H)
  low : ∀ i, y i ∈ visible D G t
  reverse : ∀ i, coupled T (applyRows M x) y i ∈ visible D G (t + (H-h i))

namespace Endpoints
variable (A : Endpoints M T h t H x y F G)
include A

theorem both (i : R) :
    coupled T (applyRows M x) y i ∈ visible D F (t + h i) := by
  refine shared (fun k hk => ?_) (visible_anti (by linarith [(A.range i).2]) (A.high i))
  have hi : k ≤ i := le_of_not_gt fun hh => hk (A.lower hh)
  exact visible_anti (by linarith [A.sorted hi]) (A.forward k)

theorem midpoint [IsDomain D] (hm : M.det ≠ 0) (ht : T.det ≠ 0) :
    Middle F G (listen L E (t+H/2) x ⊔ listen L E (t+H/2) y) := by
  refine Middle.coordinates hm ht (Middle.collect fun i => ?_) (Middle.collect fun i => ?_)
  · exact Middle.tap (mem_visible.mp (A.high i)) (mem_visible.mp (A.low i)) (by ring)
  · exact Middle.tap (mem_visible.mp (A.both i)) (mem_visible.mp (A.reverse i)) (by ring)

theorem reverse_matched {C : Matrix R R D} (hc : C.IsUpperTriangular) (i : R) :
    applyRows C (coupled T (applyRows M x) y) i ∈ visible D G (t + (H-h i)) := by
  exact backward_row hc fun k hk =>
    visible_anti (by linarith [A.sorted hk]) (A.reverse k)

#print axioms midpoint
end Endpoints

end ErdosWoods.Comparison.Orders.Tree.Polar
