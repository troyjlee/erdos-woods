import SpectralEndpoints

/-!
# Map both endpoint systems to the same residue field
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

variable {K : Type} [CommRing K] (π : D →+* K)

def reduceRows (x : R → X → D) : R → X → K :=
  fun i => π ∘ x i

omit [Fintype X] [Nonempty X] in
theorem reduce_apply (M : Matrix R R D) (x : R → X → D) :
    reduceRows π (applyRows M x) = applyRows (π.mapMatrix M) (reduceRows π x) := by
  funext i z
  simp [reduceRows,applyRows,Finset.sum_apply,Pi.smul_apply,RingHom.mapMatrix_apply]

omit [Fintype X] [Nonempty X] in
theorem reduce_coupled (M : Matrix R R D) (x y : R → X → D) :
    reduceRows π (coupled M x y) =
      coupled (π.mapMatrix M) (reduceRows π x) (reduceRows π y) := by
  rw [coupled,coupled,← reduce_apply]
  funext i z
  exact map_add π _ _

theorem Endpoints.project (A : Endpoints M T h t H x y F G) :
    Endpoints (π.mapMatrix M) (π.mapMatrix T) h t H (reduceRows π x) (reduceRows π y) F G := by
  refine ⟨A.sorted,A.range,?_,?_,fun i => visible_map π (A.high i),
    fun i => visible_map π (A.low i),?_⟩
  · intro i j hij
    change π (T i j) = 0
    rw [A.lower hij,map_zero]
  · intro i
    rw [←reduce_apply]
    exact visible_map π (A.forward i)
  · intro i
    rw [←reduce_apply,←reduce_coupled]
    exact visible_map π (A.reverse i)

#print axioms Endpoints.project

end ErdosWoods.Comparison.Orders.Tree.Polar
