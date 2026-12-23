import P.M70656

/-!
# Only small weights are used in the ideal bound

Count the two copies of each component in the proof of P.M60317.
The small chart has sum at most 44, inside the 106 allowance.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {K : w444176 d 2}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}


open private w899580 w322695 from P.M60317

omit [DecidableEq ι] in
theorem small_weights (h22 : Fintype.card (w036615 dep) ≤ 22)
    (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∑ x, (G.wt (n:=2) dep s t x:ℝ) ≤ 44 := by
  calc
    _ = ∑ α : w536022 dep, ∑ j : Fin 2, (G.wt dep s t (α,j):ℝ) :=
      Fintype.sum_prod_type _
    _ ≤ ∑ _α : w536022 dep, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro α _
      exact (Finset.sum_le_sum fun j _ => w899580 hst α.1 α.2 j).trans (w322695 zero_le_one _)
    _ ≤ 44 := by
      have c : (Fintype.card (w036615 dep):ℝ) ≤ 22 := by exact_mod_cast h22
      simp [Fintype.card_prod]
      linarith

#print axioms small_weights
end ErdosWoods.Three.Cutoff
