import SpectralSelectedShift
import SpectralSampleAverage
import SpectralTransferTrials

/-!
# Mean saving from lowering all selected pivot depths
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

variable {S : Finset ℕ} {w : ℕ} {ε : ℝ}
local notation "q₀" => Row.ratio y j

open ErdosWoods.Comparison.Orders.Metric (prior rowOrder)
namespace ReadyAt
variable {P} (T : P.ReadyAt S w L H N f ε)
local notation "hu₀" => (le_trans zero_le_one (tol_scale w))
local notation "u₀" => (1 + Haar.tol w)

open Tree.Tiling.Palette.Instructions.OrderedEquality
open ErdosWoods.Comparison.Orders.Metric (stack Admissible Short)
variable {U H₁ θ : ℝ} {G : ℕ}

open ErdosWoods.Comparison.Orders.Tree Tree.Tiling Tree.Tiling.Palette Tree.Tiling.Palette.Instructions
open Cone WindowPrice Tree.Schedule Tree.Sweep Tree.Sweep.Bands
open ErdosWoods.Comparison.Orders.Metric (forward)
open Polar
open scoped BigOperators
variable {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
    {q n₀ : ℕ} {δ : ℝ} {V₀ : Palette q F.mesh (P.rotated R) δ}
    {d₁ : Type} [Fintype d₁] {β₀ : Module.Basis d₁ ℤ (𝓞 E)}
    {η : ℝ} {I : Sector} {dir : Direction η R.shape I}
    {m₀ : Type} [Fintype m₀] [Nonempty m₀]
    {A₀ : Method β₀ m₀ R.shape} {x : (Fin n₀ → P.Alphabet) → Source E m₀ dir}
    {ε₁ U₀ g : ℝ} {hh : 0 ≤ ε₁} {Λ : V₀.Display n₀ (G^2) U₀ g}
    {Sys : System E} {J₀ : Type} [Fintype J₀] [Nonempty J₀] {ℓ : J₀ → ℕ}
    {p₀ : Fin n₀} {D B₀ : ℝ}
    [DecidableEq P.Alphabet] {C₀ : Config V₀ P.translated (P.reserveFee D) H₁ B₀ n₀ (G^2)}
    {Y : Auxiliary.Pool P.Full G}
    [Nonempty P.Alphabet] [Nonempty (Fin (G^2))] [Profiles]
    (X : Selection p₀ β₀ A₀ x hh Λ Sys ℓ C₀ Y)
    (σ : Gal(E/ℚ)) (M : T.MatrixTests U H₁ θ G)

set_option synthInstance.maxSize 4096
set_option quotPrecheck false
local notation "𝒷" => P.tunedBundle R L H N f ε (1 + Haar.tol w)
local notation "μ₀" => Selection.measure p₀ m₀ I P.Alphabet
local notation "h₀" => P.fullDepth T.t₀ U
local notation "hCost" =>
  costError (Polar.rate G * (H₁/2)) X.fee X.error (Metric.Opposite.extra θ h₀ H₁ E)
local notation "𝕃" => X.main (P.mainLetter σ) (P.reserveLetter σ) σ T.Z₀.Y T.t₀ U
local notation "ℝ₀" => X.reserve (P.mainLetter σ) (P.reserveLetter σ) σ T.Z₀.Y T.t₀ U
local notation "ℂ₀" => X.combined (P.mainLetter σ) (P.reserveLetter σ) σ T.Z₀.Y T.t₀ U

include M in
theorem pure_average :
    (𝔼 b₁, 𝔼 i, lowering (𝕃 b₁ i) Sys (P.savedDepth hu₀) / μ₀) ≤
      -(X.width / Module.finrank ℚ E * P.inputMass) + (T.Z₀.H+1)*P.inputMass +
        (𝒷).base - (𝒷).correction + (∑ i ∈ (𝒷).scalars, ((𝒷).scalar i).product) +
        (X.error + hCost) := by
  rw [X.mean_lowering (P.mainLetter σ) (P.reserveLetter σ) σ T.Z₀.Y T.t₀ U
    (fun i => (M.base i).1) (P.savedDepth hu₀) (fun i => (M.reduced i).1)]
  have h := P.pure_change T.Z₀ T.t₀ (X.width / Module.finrank ℚ E) hu₀ S
    (fun v => (r.paired v).Q) (fun v => F.refineAt q₀ v w) T.h U
  refine (sub_le_sub (T.observed_reduced R X σ M) (T.observed_base R X σ M)).trans ?_
  refine le_trans ?_ (add_le_add_left h (X.error + hCost))
  linarith only

#print axioms pure_average
end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
