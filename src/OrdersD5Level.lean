import OrdersD5Waves
import OrdersD5Sizes

/-! # Uniform D5 input estimates for a tuned program -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

namespace Program
open Palette
variable {S : Setup K D s m B ε} (P : Program S M A G l)
  {α : Type} {penalty : α → ℝ}

open Instructions
variable [Fintype α] [DecidableEq α] {symbol : α → Fin (k+1)}
    {H : ℝ} [IsGalois ℚ K] {R : Type} [Fintype R]
    (p : Fin G) (b : Fin (G^2)) (D' : Config P.V symbol penalty H (depth G) G (G^2))
    (r₀ : R → α)

theorem waves_bound (h : S.RangeRoom G)
    (hπ : ∀ a, penalty a = 0 ∨ penalty a = whole m D l)
    (j : Fin (S.batch G)) (i : slices p α × R) :
    log (Set.range fun z =>
      (D'.batch p b P.V S.β P.method (P.sources penalty) r₀).waves j z i).ncard ≤ (G:ℝ)^103 := by
  have hh : 0 ≤ (G:ℝ)^102 - 2 := sub_nonneg.mpr (le_trans
    ((by norm_num : (2:ℝ) ≤ 12).trans P.strong)
    (by simpa using power_le P.one (by decide : 1 ≤ 102)))
  refine (D'.batch_range p b P.V S.β P.method (P.sources penalty) r₀ hh
    (P.cost_length h hπ) _ _).trans ?_
  rw [sub_add_cancel,Embeddings.card K ℂ]
  exact absorb P.one (by decide : 102+1 ≤ 103) P.ranks

omit [IsGalois ℚ K] in
theorem prior_bound [Profiles]
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K) (ℓ : ℕ)
    (hc : Calibrated S.β P.method (P.sources penalty) P.eps Z W penalty
      (Tuning.time G) (Tuning.high G) (span G) (S.base G) 1 ℓ) :
    let Y := D'.batch p b P.V S.β P.method (P.sources penalty) r₀
    let T := times P.V P.eps Z (Tuning.time G) (Tuning.high G) (span G)
    Y.capacity T + P.I.mass * Fintype.card (slices p α × R) * S.batch G *
      finrank ℚ K * T.prefixDepth * log ℓ +
      W.C.cost (Y.fixed T) - W.C.cost (Y.prior T ℓ) ≤
      P.I.mass * Fintype.card (slices p α × R) * S.batch G * (G:ℝ)^110 := by
  have hx := D'.batch_shortfall p b P.V S.β P.method (P.sources penalty) P.eps Z W r₀
    (power_le P.one (by decide)) (by unfold span; positivity) hc
  simp only [Fintype.card_fin,mul_one] at hx
  have hI := P.I.mass_pos
  exact hx.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ P.one))

#print axioms waves_bound
#print axioms prior_bound
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
