import OrdersLevelRecovery

/-! # A vanishing selection cost and a uniform error for every program -/
set_option maxRecDepth 13000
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


include P
variable {H X : ℝ}

theorem margins (hH : 2*H^2 ≤ l) :
    precision l * H ≤ 1 ∧ depth G + G*H ≤ span G := by
  have hl : (12:ℝ) ≤ l := P.large
  have h₀ : (0:ℝ) < l := by linarith
  have hh : H ≤ (l:ℝ) := by nlinarith
  refine ⟨?_,?_⟩
  · rw [precision,one_div,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hh.trans (by simpa using power_le (by linarith : (1:ℝ) ≤ l) (by decide : 1 ≤ 4))
  · have hc : (l:ℝ) ≤ G := by exact_mod_cast P.linear
    have h₁ := absorb P.one (by decide : 1+1 ≤ 6) (hh.trans hc)
    unfold span depth
    have h₂ := absorb P.one (by decide : 6+1 ≤ 250)
      (show (2:ℝ) ≤ G by exact_mod_cast P.two)
    linarith only [h₁,h₂]

theorem inference (hH : 2*H^2 ≤ l) :
    Sweep.Tensor.spread G H (precision l) (deficit l)
      (Instructions.limitRate K (S.base G) (depth G) G)
      (Instructions.startupLoss K (margin l)) 1 ≤ bound K l :=
  spread_bound ((by norm_num : (10:ℝ) ≤ 12).trans P.large) P.eq hH P.power P.ranks P.high

theorem step_error :
    (P.debit+unit G)/(Fintype.card (Fin (S.batch G))*P.I.mass) ≤ 1/l := by
  have hb := P.packet.hb
  have hm := P.I.mass_pos
  have hx := P.linear
  have hl : (0:ℝ) < l := lt_of_lt_of_le (by norm_num) P.large
  rw [Fintype.card_fin,div_le_div_iff₀ (by positivity) hl,one_mul]
  have hu : 0 ≤ unit G := by unfold unit; positivity
  have hd : 0 ≤ P.debit := by unfold debit; positivity
  calc
    _ ≤ (4*unit G+P.debit+unit G)*G := by gcongr;linarith
    _ ≤ _ := by linarith only [P.small_debit,mul_nonneg hm.le (Nat.cast_nonneg (S.batch G))]

theorem selected_error (hx : X ≤ bound K l) :
    2*X/G + (P.debit+unit G)/(Fintype.card (Fin (S.batch G))*P.I.mass) ≤ loss K l := by
  have hl : (0:ℝ) < l := lt_of_lt_of_le (by norm_num) P.large
  refine le_trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num))
      (Nat.cast_nonneg _)) P.step_error) ?_
  rw [P.eq,Nat.cast_pow,bound,loss]
  apply le_of_eq
  field_simp
  ring

#print axioms selected_error
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
