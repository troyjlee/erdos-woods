import Three.Residue.Start
import Three.Residue.TripleAdd

/-!
# Width and logarithmic cost of one amplification

The two hard budgets at a successor are the input to the box
combination and the input to the final correction. The inequalities
here are stated with separate budgets for range and height.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators

namespace Window

theorem step_room [v080436] [TowerRow] {s : Sc} (h : Window s) {k : ℕ} (hk : k < 2) :
    let P := price s ^ k
    let Θ := price s
    let ρ := (rho s : ℝ)
    let l := s.lam
    let t := v594492 s
    let D := fund s
    16 * (6 * P * l * t ^ 2) ≤ P * stageWidth s ∧ 3 * (3 * P * D) ≤ s.J^2/10 ∧
    2 * (ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2)) ≤ (P * Θ) * stageWidth s ∧
    ρ * (6 * (3 * P * D) + 2 * (P * D)) ≤ s.J^2/10 ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * D) + 2 * (P * D)) + (P * Θ) * D ≤ 3 * (P * Θ) * D := by
  intro P Θ ρ l t D
  have hρ : 1 ≤ ρ := by exact_mod_cast h.rho_one
  have hP : 1 ≤ P := one_le_pow₀ h.price_one
  have hΘ : 10 * ρ ≤ Θ := h.price_lower
  have fp : 0 < D := h.fund_pos
  have floor : 10^6 ≤ l * t^2 := h.product_floor
  have a : 0 ≤ l*t^2 := by linarith only [floor]
  have b : 0 ≤ ρ := by linarith only [hρ]
  have c : 0 ≤ P := by linarith only [hP]
  have x₁ := mul_le_mul_of_nonneg_right hP a
  have x₂ := mul_le_mul_of_nonneg_right hρ (mul_nonneg c a)
  have x₃ := mul_le_mul_of_nonneg_right hΘ (mul_nonneg c a)
  have x₄ := mul_le_mul_of_nonneg_left x₁ b
  have y₁ := mul_le_mul_of_nonneg_right hP fp.le
  have y₂ := mul_le_mul_of_nonneg_right hρ (mul_nonneg c fp.le)
  have y₃ := mul_le_mul_of_nonneg_right hΘ (mul_nonneg c fp.le)
  have y₄ := mul_le_mul_of_nonneg_left y₁ b
  have pay : 1000 * price s ^ (k+1) * fund s ≤ s.J^2/10 := by
    refine le_trans ?_ (h.boost_fund (show k+1 ≤ 2 from hk))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.price_pow _) (by norm_num))
      h.fund_pos.le
  rw [pow_succ] at pay
  change 1000 * (P * Θ) * D ≤ s.J^2/10 at pay
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change 16 * (6 * P * l * t ^ 2) ≤ P * (1000 * l * t ^ 2)
    linarith only [mul_nonneg c a]
  · linarith only [y₁,y₂,y₃,y₄,pay,fp]
  · change 2 * (ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2)) ≤ (P * Θ) * (1000 * l * t ^ 2)
    linarith only [x₁,x₂,x₃,x₄,a]
  · linarith only [y₁,y₂,y₃,y₄,pay,fp]
  · linarith only [x₁,x₂,x₃,x₄,floor]
  · linarith only [y₁,y₂,y₃,y₄,fp]

/-- The separate arithmetic bounds for the archimedean errors in
P.M79209 still apply. They only use this smaller product bound. -/
theorem boost_room [v080436] [TowerRow] {s : Sc} (h : Window s) {k : ℕ} (hk : k < 2) :
    40 * (rho s : ℝ) * boost s ^ k * v594492 s ^ 2 ≤ s.lam := by
  have hp := h.pos
  have w := h.boost_width (show k+1 ≤ 2 from hk)
  rw [pow_succ] at w
  have r := mul_le_mul_of_nonneg_right h.boost_lower
    (mul_nonneg (pow_nonneg (zero_le_one.trans h.boost_one) k) (sq_nonneg (v594492 s)))
  have q : 1000 * (boost s ^ k * boost s) * v594492 s ^ 2 ≤ v594492 s ^ 19 :=
    le_of_mul_le_mul_left (by linarith only [w.trans h.width19]) h.positive
  have l : 0 ≤ (rho s : ℝ) * boost s ^ k * v594492 s ^ 2 :=
    mul_nonneg (mul_nonneg (rho s).2 (pow_nonneg (zero_le_one.trans h.boost_one) _)) (sq_nonneg _)
  linarith only [q,l,r,h.room (show 19 ≤ 40 by decide)]

end Window
end ErdosWoods.Three.Residue
