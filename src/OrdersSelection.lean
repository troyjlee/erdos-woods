import OrdersPickedPrice
import SpectralSelection

/-! # From the tuned configuration to the selected cost comparison -/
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

namespace Picked
variable {P Y Z W p C}
  (a : P.Picked Y Z W p C) {X : Type} [Fintype X] (r : X → α) (b : Fin (G^2))
include a


theorem height_le : H ≤ depth G := by
  have hh := a.hh
  have hl : H ≤ (l:ℝ) := by nlinarith [P.large]
  exact (hl.trans (Nat.cast_le.mpr P.linear)).trans
    (by simpa [Tuning.depth] using power_le P.one (by decide : 1 ≤ 6))

theorem radial_room : depth G + H + depth G + G*H ≤ span G := by
  have hh := a.hh
  have hl : H ≤ (G:ℝ) :=
    le_trans (show H ≤ (l:ℝ) by nlinarith [P.large]) (Nat.cast_le.mpr P.linear)
  have he := absorb P.one (by decide : 1+1 ≤ 6) hl
  have ht := absorb P.one (by decide : 6+1 ≤ 250)
    ((by norm_num : (4:ℝ) ≤ 12).trans P.strong)
  unfold span
  have hn := a.height_le
  unfold Tuning.depth at hn ⊢
  linarith only [he,ht,hn]

def selection : Selection p S.β P.method (P.sources penalty) P.eps Z W (positions D G) C Y where
  t := Tuning.time G
  N := Tuning.high G
  u := span G
  w := S.base G
  z := depth G
  margin := Tuning.margin l
  spread := bound K l
  slack := loss K l
  radius := depth G
  lower := fun _ => P.floor
  j := Fintype.card s.Leaf
  columns := a.hb
  height := a.hH
  tight := a.tight
  wins := a.wins
  spread_nonneg := by unfold bound; positivity
  reaches := a.height_le
  radius_pos := by have := P.pos; unfold Tuning.depth; positivity
  starts := le_rfl
  depth := a.radial_room
  log_bound := absorb P.one (by decide : 5+1 ≤ 6) ((by norm_num : (4:ℝ) ≤ 12).trans P.strong)
  ordered := power_le P.one (by decide)
  small := pitch_small ((by norm_num : (10:ℝ) ≤ 12).trans P.strong)
  padded := P.pad
  delay := P.time
  mesh := P.tile.mesh
  precision := by unfold Tuning.tolerance; positivity
  margin_nonneg := by unfold Tuning.margin; positivity
  startup := P.begin_cost a.hπ
  penalty_le := fun i => (P.raw_bound a.hπ i).2
  clearance := fun i => clearance ((by norm_num : (4:ℝ) ≤ 12).trans P.strong)
    P.low a.ready.h₁ (a.ready.hp i)
  positive := a.ready.hj
  enough := le_rfl
  remote := a.ready.hg
  nonzero := a.ready.hℓ
  ready := a.ready.rdy

#print axioms selection
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
