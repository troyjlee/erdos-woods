import OrdersPicked

/-! # Single-block bounds at a common chosen position -/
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

def timing := times P.V P.eps Z (Tuning.time G) (Tuning.high G) (span G)

def reserve (K α : Type) [Field K] [NumberField K] [Fintype α] (G l : ℕ) :=
  (Fintype.card α:ℝ) * (2*bound K l*((G^8:ℕ):ℝ)/((G^40:ℕ):ℝ))

theorem reserve_le (K α : Type) [Field K] [NumberField K] [Fintype α]
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ l : ℕ in atTop, reserve K α (l^8) l ≤ δ := by
  filter_upwards [extension_eventually K α hδ,eventually_ge_atTop 1] with l h hl
  exact h _ (Nat.pow_le_pow_right (pow_pos hl _) (by decide))


namespace Picked
variable {P Y Z W p C}
  (a : P.Picked Y Z W p C) {X : Type} [Fintype X] (r : X → α) (b : Fin (G^2))
include a


theorem wave [IsGalois ℚ K] (j : Fin (S.batch G)) (i : slices p α × X) :
    log (Set.range fun z =>
      (C.batch p b P.V S.β P.method (P.sources penalty) r).waves j z i).ncard ≤ (G:ℝ)^103 :=
  P.waves_bound p b C r a.room.range a.hπ j i

theorem prior [Profiles] (i : Fin (G^40)) :
    let L := C.batch p b P.V S.β P.method (P.sources penalty) r
    let T := P.timing Z
    L.capacity T + P.I.mass * Fintype.card (slices p α × X) * S.batch G *
      finrank ℚ K * T.prefixDepth * log (positions D G i) +
      W.C.cost (L.fixed T) - W.C.cost (L.prior T (positions D G i)) ≤
      P.I.mass * Fintype.card (slices p α × X) * S.batch G * (G:ℝ)^110 :=
  P.prior_bound p b C r Z W _ (a.calibrated i)

#print axioms wave
#print axioms prior
#print axioms reserve_le
end Picked
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
