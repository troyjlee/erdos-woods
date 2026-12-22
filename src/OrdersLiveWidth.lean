import OrdersLiveUniform

/-! # Reexpress the unprimed width as residual width plus the prefix charge -/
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


open scoped BigOperators
theorem live_width [Nonempty P.Alphabet] {I : Type} [Fintype I] [Nonempty I]
    (moduli : I → ℕ) :
    P.meanWidth W₁ =
      (meanResidual E π₀ G (S₀.base G) moduli / Module.finrank ℚ E) * P.inputMass +
      (𝔼 j, log (moduli j)) * P.inputMass := by
  rw [meanWidth,freeWidth_mean]
  unfold meanResidual Instructions.residual
  rw [expect_sub_distrib,←mul_expect,expect_sub_distrib,expect_const univ_nonempty,
    expect_const univ_nonempty]
  have hE : (Module.finrank ℚ E:ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'
  field_simp
  ring

theorem live_price [Nonempty P.Alphabet] {J₀ : Type} [Fintype J₀] [Nonempty J₀]
    (moduli : J₀ → ℕ) (d' h' n' : ℕ) (f' : ℕ → ℝ) (frame : ℝ) :
    P.principalPrice R W₁ L₁ d' h' n' f' frame =
      (meanResidual E π₀ G (S₀.base G) moduli / Module.finrank ℚ E) * P.inputMass +
      (P.history R L₁ + (𝔼 j, log (moduli j)) * P.inputMass) +
        ∑ j, (P.bundle R d' h' n' f' frame).leaves j := by
  rw [principalPrice,P.live_width R (S₀:=S₀) (l:=l) i moduli]
  ac_rfl

#print axioms live_price
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
