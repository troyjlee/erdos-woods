import OrdersTrialPack
import SpectralSampleEquality
import SpectralMixedAverage

/-!
# Recovering the pure and mixed changes from every funded trial
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)

    {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}

open Tree.Tiling Tree.Tiling.Palette Tree.Polar
open Cone WindowPrice Tree.Schedule Sweep Sweep.Bands
open Tree.Tuning Tree.Tuning.Program Polar Cascade
open scoped BigOperators
variable [Profiles] [Nonempty P.Alphabet]

namespace TrialPack
attribute [local instance] batch Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {P W R} {Sys : WindowPrice.System E} {U H₁ : ℝ} {l : ℕ}
    (T : P.TrialPack W R Sys U H₁ G l)
local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)
local notation "L₁" => T.config.elapsed T.i T.prog.V T.setup.β

open ReadyAt
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
local notation "ν₀" => (zero_le_one.trans (tol_scale w))
local notation "𝒷" => P.tunedBundle R L H N f ε₀ (1 + Haar.tol w)
local notation "μ₀" => Selection.measure T.i (Fin (T.setup.batch G)) T.prog.I P.Alphabet
local notation "X₀" => T.picked.selection
local notation "FAC" => P.trials_factor W R T.config T.i T.prog.V T.setup.β T.prog.method
  (T.prog.sources π₀) T.prog.eps T.disp T.hm T.contest
variable {θ : ℝ} (M : W.MatrixTests U H₁ θ G)

variable (σ : Gal(E/ℚ)) (b₁ : Fin (G^2)) (k : Fin (G^40))
local notation "𝕃" => T.picked.selection.main (P.mainLetter σ) (P.reserveLetter σ) σ W.Z₀.Y W.t₀ U
local notation "ℝ₀" => T.picked.selection.reserve (P.mainLetter σ) (P.reserveLetter σ) σ W.Z₀.Y W.t₀ U
local notation "ℂ₀" => T.picked.selection.combined (P.mainLetter σ) (P.reserveLetter σ) σ W.Z₀.Y W.t₀ U

omit [Nonempty P.Alphabet] in
theorem pure_value :
    (T.run (σ,b₁,k)).pure Sys.C = lowering (𝕃 b₁ k) Sys (P.savedDepth ν₀) := by
  rw [Selection.main_eq]
  rfl

omit [Nonempty P.Alphabet] in
theorem mixed_value :
    (T.run (σ,b₁,k)).reserve.increment Sys.C =
      ∑ v ∈ points E S, v.place.weight *
        combining (𝕃 b₁ k) (ℝ₀ b₁ k) (ℂ₀ b₁ k) Sys (P.localFlags ν₀ v) := by
  rw [Selection.main_eq, Selection.reserve_eq, Selection.combined_eq]
  rfl

#print axioms pure_value
#print axioms mixed_value

end TrialPack

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
