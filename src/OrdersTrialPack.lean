import OrdersTrialsPrior

/-! The choices fixed simultaneously for every calibration estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option synthInstance.maxSize 4096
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

/-- All algebraic data for the nominal and extended prefix sweeps. -/
structure TrialPack (Sys : WindowPrice.System E) (U H₁ : ℝ) (G l : ℕ) where
  B : ℝ
  ε : ℝ
  setup : Setup E (modulusBase S) R.shape R.shape.height B ε
  [batch : Nonempty (Fin (setup.batch G))]
  prog : Program setup F.mesh (P.rotated R) G l
  g : ℝ
  disp : prog.V.Display G (G^2) G g
  pool : Auxiliary.Pool P.Full G
  i : Fin G
  config : Config prog.V P.translated (P.reserveFee (whole R.shape.height (modulusBase S) l))
    H₁ (Tuning.depth G) G (G^2)
  picked : prog.Picked pool disp Sys i config
  m' : ℕ
  hm : 0 < m'
  θ : ℝ
  contest : P.Contest W R config i prog.V prog.eps disp hm G (Tuning.depth G) U θ (pitch G)

namespace TrialPack
attribute [local instance] batch Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {P W R} {Sys : WindowPrice.System E} {U H₁ : ℝ} {l : ℕ}
    (T : P.TrialPack W R Sys U H₁ G l)
local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)
local notation "L₁" => T.config.elapsed T.i T.prog.V T.setup.β

def run :=
  P.trials W R T.config T.i T.prog.V T.setup.β T.prog.method (T.prog.sources π₀)
    T.prog.eps T.disp T.hm T.contest

def width := (T.picked.selection.width / Module.finrank ℚ E) * P.inputMass

def prefixes := P.history R L₁ + (𝔼 j, log (positions (modulusBase S) G j)) * P.inputMass

/-- Those calibration terms independent of the matrix predictor and portal. -/
structure Costs (δ : ℝ) where
  price : Gal(E/ℚ) × Fin (G^2) × Fin (G^40) → ℝ
  allowed : ∀ i ∈ univ, Allowance Sys (T.run i).bench.κ (T.run i).bench.T (price i)
  prior : ∀ {a : ℝ}, W.MatrixTests U H₁ a G →
    Trial.avg univ T.run (fun t => t.prior Sys.C) ≤ δ
  markers : Trial.outlay univ T.run price ≤ T.width + T.prefixes +
    (∑ j, (P.bundle R L H N f (P.frameCost ε₀)).leaves j) + δ
  saving : T.prefixes ≤ Trial.avg univ T.run Trial.paid + δ

#print axioms Costs
end TrialPack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
