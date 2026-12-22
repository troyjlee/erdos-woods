import OrdersLiveAverage
import SelectedArchiveLaunch

/-! Main- and reserve-marker allowance for the funded trial family. -/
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
variable {l m₁ : ℕ} {H₁ U B ε : ℝ}
    {S₀ : Setup E (modulusBase S) R.shape m₁ B ε}
    (V₁ : Program S₀ F.mesh (P.rotated R) G l)
    (i : Fin G)
    (D₁ : Config V₁.V P.translated (P.reserveFee (whole m₁ (modulusBase S) l)) H₁
      (Tuning.depth G) G (G^2))
    {g : ℝ} (Λ : V₁.V.Display G (G^2) G g) {m' : ℕ} (hm : 0 < m') {θ : ℝ}
    [Profiles] [Nonempty P.Alphabet] [Nonempty (Fin (S₀.batch G))]
    (T : P.Contest W R D₁ i V₁.V V₁.eps Λ hm G (Tuning.depth G) U θ (pitch G))

local notation "π₀" => P.reserveFee (whole m₁ (modulusBase S) l)
local notation "L₁" => D₁.elapsed i V₁.V S₀.β
local notation "V₂" => V₁.sources π₀
local notation "MASS" => Selection.measure i (Fin (S₀.batch G)) V₁.I P.Alphabet
local notation "MOD" => positions (modulusBase S) G
local notation "RUN" => P.trials W R D₁ i V₁.V S₀.β V₁.method V₂ V₁.eps Λ hm T
local notation "FAC" => P.trials_factor W R D₁ i V₁.V S₀.β V₁.method V₂ V₁.eps Λ hm T

variable {δ' : ℝ} (acc : P.Accuracy R δ')
    (hl : PowerLimits E R.shape P.paletteSize G ε acc.ξ acc.high)
    (hB : ModO.repConstant S₀.β + B = Residue.Family.margin S₀.β)
    {Sys : WindowPrice.System E} (hs : LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells

include hl hB hs hd
theorem trials_live {d₁ : ℝ}
    (hc : ∀ σ b₁, D₁.extras i b₁ V₁.V S₀.β V₁.method V₂
      (P.mainLetter σ) V₁.eps Λ (Tuning.time G) (P.reserveLetter σ) ≤ MASS * d₁) :
    ∃ price,
      (∀ x ∈ univ, Allowance Sys (RUN x).bench.κ (RUN x).bench.T (price x)) ∧
      Trial.outlay univ (RUN) price ≤
        (meanResidual E π₀ G (S₀.base G) MOD / Module.finrank ℚ E) * P.inputMass +
        (P.history R L₁ + (𝔼 k, log (MOD k)) * P.inputMass) +
        (∑ j, (P.bundle R L H N f (P.frameCost ε₀)).leaves j) + δ' + d₁ := by
  exact P.live_average R V₁ i D₁ Λ W.Z₀ W.t₀ U acc hl hB L H N f
    (P.frameCost ε₀) hs hd hc RUN FAC (fun _ _ _ _ h => ⟨h,rfl⟩)

#print axioms trials_live
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
