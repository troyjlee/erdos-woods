import OrdersSelection
import SpectralMixedScore

/-! # Decay of the mean selection, auxiliary reserve, and mixed row errors -/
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

def selectionError (K α : Type) [Field K] [NumberField K] [Fintype α] (H : ℝ) (G l : ℕ) :=
  Palette.Instructions.tolerance α H (loss K l) (bound K l) (depth G)

def selectionFee (K R : Type) [Field K] [NumberField K] [Fintype R] (H : ℝ) (G l : ℕ) :=
  Polar.rate G * (H/2) * (Fintype.card R * (finrank ℚ K * (margin l+10)))

private theorem shrinking (a : ℝ) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun l : ℕ => a / (l:ℝ)^n) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hn).comp tendsto_natCast_atTop_atTop)

theorem selectionError_tendsto (K α : Type) [Field K] [NumberField K] [Fintype α] (H : ℝ) :
    Tendsto (fun l : ℕ => selectionError K α H (l^8) l) atTop (nhds 0) := by
  let c := 2*(4*(finrank ℚ K:ℝ)+2)*H
  have he := ((loss_tendsto K).add (shrinking c (by decide : (41:ℕ) ≠ 0))).const_mul
    (Fintype.card α:ℝ)
  rw [zero_add,mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have h : (l:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
  simp only [selectionError,Palette.Instructions.tolerance,depth,bound,c,Nat.cast_pow]
  field_simp

theorem selectionFee_tendsto (K R : Type) [Field K] [NumberField K] [Fintype R] (H : ℝ) :
    Tendsto (fun l : ℕ => selectionFee K R H (l^8) l) atTop (nhds 0) := by
  let c := (Fintype.card R:ℝ)*finrank ℚ K*H/2
  have he := (shrinking c (by decide : (14:ℕ) ≠ 0)).add
    (shrinking (10*c) (by decide : (16:ℕ) ≠ 0))
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with l hl
  have h : (l:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
  simp only [selectionFee,Polar.rate,Polar.Adjustable.fraction,Fintype.card_fin,
    margin,Nat.cast_pow,c]
  field_simp

theorem mixedError_tendsto (K R : Type) [Field K] [NumberField K] [Fintype R] (H : ℝ)
    (m : ℕ) (hD : 1 < D) :
    Tendsto (fun l => Metric.Mixed.error R K H (whole m D l)) atTop (nhds 0) :=
  (Metric.Mixed.error_small (K:=K) (R:=R) H).comp (whole_tendsto m hD)

namespace Program.Picked
open Palette Instructions
variable {S : Setup K D s m B ε} {P : Program S M A G l} {R : Type} [Fintype R]
    {Y : Auxiliary.Pool R G} {α : Type} [Fintype α] [DecidableEq α]
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H : ℝ}
    {g : ℝ} {Z : P.V.Display G (G^2) G g} {W : System K}
    {p : Fin G} {C : Config P.V symbol penalty H (depth G) G (G^2)}
    (a : P.Picked Y Z W p C)

theorem error_eq : a.selection.error = selectionError K α H G l := rfl

theorem fee_eq :
    Polar.rate G * (H/2) * a.selection.fee = selectionFee K R H G l := rfl

end Program.Picked

#print axioms selectionError_tendsto
#print axioms selectionFee_tendsto
#print axioms mixedError_tendsto
end ErdosWoods.Comparison.Orders.Tree.Tuning
