import SelectedCascadeMask
/-! Age-dependent transmission on all simultaneously affected channels. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Aged
open Gate
variable {a : D → ℝ} {A : Setup D} {R : Matrix D D ℂ} {r : ℝ}
  (g : Aged a A R) (d : Damping R r)

private theorem ne_entries {M : Matrix D D ℂ} (h : M ≠ 0) : ∃ i j, M i j ≠ 0 := by
  by_contra! f
  exact h (Matrix.ext fun i j => f i j)

include g in
theorem split (t : ℝ) : A.gate.Cut (early a R t) (cell a R t) := by
  constructor
  · by_contra h
    obtain ⟨i,j,hij⟩ := ne_entries h
    obtain ⟨k,hk,hj⟩ := Along.product hij
    obtain ⟨l,hl,hi⟩ := Along.product hk
    have hb : a l < t := (cut_ne (show early a R t l i ≠ 0 from hl)).1
    exact hb.ne ((g.C l k hi).trans (cut_ne hj).1)
  · by_contra h
    obtain ⟨i,j,hij⟩ := ne_entries h
    obtain ⟨k,hk,hj⟩ := Along.product hij
    obtain ⟨l,hl,hi⟩ := Along.product hk
    have hb : a i < t := (cut_ne hl).1
    rw [g.jump _ _ (cut_ne hl).2,g.T l k hi,show a k = t from (cut_ne hj).1] at hb
    linarith
  · by_contra h
    obtain ⟨i,j,hij⟩ := ne_entries h
    obtain ⟨k,hk,hj⟩ := Along.product hij
    obtain ⟨l,hl,hi⟩ := Along.product hk
    have hb : a i = t := (cut_ne hl).1
    rw [g.jump _ _ (cut_ne hl).2,g.T l k hi,show a k = t from (cut_ne hj).1] at hb
    linarith

include g in
theorem before {i j} (h : R i j ≠ 0) : early a R (a i) = upto a R (a j) := by
  ext k l
  have he : a k < a i ↔ a k ≤ a j := by
    constructor
    · intro hki
      have hki' := g.gap _ _ hki
      linarith [g.jump _ _ h]
    intro hkj
    linarith [g.jump _ _ h]
  simp [early,upto,cut,he]

include g d in
theorem top (h : D → ℂ) {i t} (ht : t ≤ a i) :
    A.gate.main (upto a R t) h i =
    (A.gate.T *ᵥ (h + upto a R t *ᵥ A.gate.main (upto a R t) h)) i := by
  let V := upto a R t
  have hd : Damping V r := cut_damp d _
  have hw : A.gate.Runs V h 0 (A.gate.main V h) (A.gate.rear V h) := A.gate.solution hd _ _
  have hs : (A.gate.F *ᵥ (Vᵀ *ᵥ A.gate.rear V h)) i = (A.gate.F *ᵥ 0) i := by
    apply g.F.apply
    intro j hij
    apply sum_eq_zero
    intro k _
    change V k j * _ = 0
    by_cases hv : V k j = 0
    · rw [hv,zero_mul]
    have hk : a k ≤ t := (cut_ne hv).1
    linarith [g.jump k j (cut_ne hv).2]
  have H := congrFun hw.head i
  rw [Pi.add_apply, zero_add,hs,mulVec_zero,Pi.zero_apply,add_zero] at H
  exact H

end Aged
#print axioms Aged.top
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
