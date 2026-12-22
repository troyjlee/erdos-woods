import OrdersWavesPost

/-! # The programmed prior allowance including the full terminal margins -/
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

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


open Palette Instructions

variable {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} (Z : P.V.Display G (G^2) G g) (W : System K)
    (p : Fin G) (C : Config P.V symbol penalty H (depth G) G (G^2))


open Schedule

namespace Picked
variable {P Y Z W p C}
  (a : P.Picked Y Z W p C) {X : Type} [Fintype X] (r : X → α) (b : Fin (G^2))
include a



theorem initial_top (i : slices p α) :
    C.initial p (depth G) i + H ≤ 2 * depth G := by
  have hl := P.large
  have hh : H ≤ (l:ℝ) := by nlinarith [a.hh]
  have hc : (l:ℝ) ≤ G := by exact_mod_cast P.linear
  have h₁ := absorb P.one (by decide : 1+1 ≤ 6) (hh.trans hc)
  have hz : 0 ≤ depth G := by unfold depth; positivity
  exact (C.initial_range p a.hH hz (u:=2 * depth G)
    (by unfold depth;linarith only [h₁]) i).2

omit a in
theorem joined_count :
    let L := C.batch p b P.V S.β P.method (P.sources penalty) r
    Fintype.card (Book.join L.book).Index ≤
      Fintype.card (slices p α × X) * Fintype.card (P.V.Index G (G^2)) := by
  let L := C.batch p b P.V S.β P.method (P.sources penalty) r
  change Fintype.card ((i : slices p α × X) × (L.book i).Index) ≤ _
  rw [Fintype.card_sigma,← smul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  exact (P.V.path_count S.β (p:=C.itinerary p b r i) (appended_legal p b _)).2

omit a in
theorem pad_top :
    Tuning.time G * (Fintype.card (P.V.Index G (G^2))*(2*slack G)) ≤ 1 := by
  refine (le_add_of_nonneg_left ?_).trans P.error
  unfold span tolerance
  positivity


theorem prior_full [Profiles] (i : Fin (G^40)) :
    let L := C.batch p b P.V S.β P.method (P.sources penalty) r
    let T := P.timing Z
    L.total T (positions D G i) + W.C.cost (L.fixed T) -
      W.C.cost (L.prior T (positions D G i)) ≤
      P.I.mass * Fintype.card (slices p α × X) * S.batch G * ((G:ℝ)^110+1) := by
  intro L T
  have h₁ : (Fintype.card (Book.join L.book).Index:ℝ) ≤
      Fintype.card (slices p α × X) * (Fintype.card (P.V.Index G (G^2)):ℝ) := by
    exact_mod_cast joined_count (P:=P) (C:=C) (p:=p) r b
  have h₂ : T.markerDepth * (Fintype.card (Book.join L.book).Index * (2*T.slack)) ≤
      (Fintype.card (slices p α × X):ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*slack G from mul_nonneg (by norm_num) P.eps))
      (show 0 ≤ Tuning.time G by unfold Tuning.time; positivity)) ?_
    rw [mul_assoc (Fintype.card _ : ℝ),mul_left_comm T.markerDepth]
    exact mul_le_of_le_one_right (by positivity) (pad_top (P:=P))
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ (S.batch G:ℝ)*P.I.mass from mul_nonneg (by positivity) P.I.mass_pos.le)
  have h₄ := a.prior r b i
  rw [PacketBatch.total_eq,headRate,Fintype.card_fin]
  dsimp only [L,T] at h₃ ⊢
  linarith only [h₃,h₄]

#print axioms prior_full
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
