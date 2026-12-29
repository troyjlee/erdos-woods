import Three.Decoupled.Frame

/-! # Full rows and the extra precision required for rows of mass at most 16 -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466
open w403962 w403962.w816080

variable {A : v746865} {d : v622112 A}

def SupplyDec (K : w444176 d 2) (e_small H_supply : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 16 →
        K.w876224 Z a y e_small 100 1 ∧
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + H_supply * K.w014017 ^ 2 * K.J)

/-- Keep the actual weight in the error estimate for a fine row. -/
def SupplyMass (K : w444176 d 2) (e_small H_supply : ℝ) : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (a : σ × Fin 2 → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
    4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 ∧
      (∑ x, (a x : ℝ) ≤ 16 →
        K.w876224 Z a y (e_small * max 1 (∑ x, (a x : ℝ))) 100 1 ∧
        K.w876224 Z a y (K.rowRadius 33) 100 1 ∧
        d.D y ≤ K.w557612 z a + H_supply * K.w014017 ^ 2 * K.J)

theorem SupplyMass.toSupplyDec {K : w444176 d 2} {e_small H_supply : ℝ}
    (hs : SupplyMass K e_small H_supply) (he : 0 ≤ e_small) :
    SupplyDec K (e_small * 16) H_supply := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, good, row, fine⟩ := hs Z z a hz hc ha
  refine ⟨y,good,row,fun h => ?_⟩
  obtain ⟨⟨hr,B,hB,hf⟩,rest⟩ := fine h
  exact ⟨⟨hr,B,hB,fun P hp hP E hE => (hf P hp hP E hE).trans
    (mul_le_mul_of_nonneg_left (max_le (by norm_num) h) he)⟩,rest⟩

theorem SupplyDec.toSupply {K : w444176 d 2} {e_small H_supply : ℝ}
    (hs : SupplyDec K e_small H_supply) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
      (a : σ × Fin 2 → ℝ≥0),
      (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) →
      4 * Fintype.card σ ≤ 100 * K.Q ^ 11 → ∑ x, (a x : ℝ) ≤ 106 * (K.Q : ℝ) ^ 22 →
      ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.rowRadius 11) 100 1 := by
  intro σ _ _ Z z a hz hc ha
  obtain ⟨y, hy1, hy2, -⟩ := hs Z z a hz hc ha
  exact ⟨y, hy1, hy2⟩

end ErdosWoods.Three.Decoupled
