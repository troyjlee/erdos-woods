import Three.Levels.Powers

/-!
# The initial-row interface

The positive translation uses distance Λ/(512 Q^11) over the full weight range.
Small weights additionally use distance Λ/(512 Q^33) and the refined height estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

def Supply (K : w444176 d 2) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 106 →
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + K.w717789 10 * K.w014017 * K.J)

end ErdosWoods.Three.Levels
