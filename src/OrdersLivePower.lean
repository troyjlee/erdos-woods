import OrdersOldCharge
import OrdersPowerBounds
import OrdersBatchEnergy

/-! # Power and calibration for the main batch on the paired alphabet -/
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)


open Tree.Tiling Tree.Tiling.Palette Tree.Tiling.Palette.Instructions
open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice
open Tree.Schedule Sweep Sweep.Bands

open Tree.Tuning Tree.Tuning.Program
open Polar Cascade
variable {G l D m₁ : ℕ} {u' B ε : ℝ}
    {S₀ : Setup E D R.shape m₁ B ε}
    (V₁ : Program S₀ F.mesh (P.rotated R) G l)
    (i : Fin G) (b₁ : Fin (G^2))
    (D₁ : Config V₁.V P.translated (P.reserveFee (whole m₁ D l)) u' (Tuning.depth G) G (G^2))
    {g : ℝ} (Λ : V₁.V.Display G (G^2) G g) (σ : Gal(E/ℚ))
    {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')
    (t₀ : Index P.plan.process.grade → ℝ) (u₂ : ℝ) (ℓ : ℕ)
    {δ' : ℝ} (acc : P.Accuracy R δ')
    (hl : PowerLimits E R.shape P.paletteSize G ε acc.ξ acc.high)
    (hB : ModO.repConstant S₀.β + B = Residue.Family.margin S₀.β)

local notation "π₀" => P.reserveFee (whole m₁ D l)
local notation "W₁" => freeWidth i π₀ (S₀.base G)
local notation "L₁" => D₁.elapsed i V₁.V S₀.β
local notation "ROW" => P.markRows R D₁ i b₁ V₁.V S₀.β V₁.method (V₁.sources π₀) σ

private theorem policy_values (m d l : ℕ) (x : P.Alphabet) :
    P.reserveFee (whole m d l) x = 0 ∨ P.reserveFee (whole m d l) x = whole m d l := by
  rcases x with ⟨g,x|x⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

include hl hB in
theorem live_power (u : slices i P.Alphabet) (k : P.Packets) (j : R.shape.Leaf) :
    Active.Energy j (ROW u k) (P.radii R W₁ L₁ acc.ξ u k j) := by
  have h := V₁.batch_power i b₁ D₁ (P.mainLetter σ) (P.fullAllocation R) σ
    (P.policy_values m₁ D l) (P.shows R σ) (P.full_small R) hl.margin hB (u,.inl k) j
  exact PacketBatch.pair_power
    (D₁.batch i b₁ V₁.V S₀.β V₁.method (V₁.sources π₀) (P.mainLetter σ))
    (D₁.batch i b₁ V₁.V S₀.β V₁.method (V₁.sources π₀) (P.reserveLetter σ))
    (u,.inl k) σ h

include hl b₁ σ in
theorem live_bounds (u : slices i P.Alphabet) (k : P.Packets) (j : R.shape.Leaf) :
    let y := P.radii R W₁ L₁ acc.ξ u k j
    acc.high ≤ y ∧ Tuning.slack G * y ≤ acc.high⁻¹ :=
  V₁.active_radius i b₁ D₁ (P.mainLetter σ) (P.fullAllocation R) σ
    (P.policy_values m₁ D l) (P.shows R σ) (P.full_small R) hl acc.large (u,.inl k) j

#print axioms live_power
#print axioms live_bounds
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
