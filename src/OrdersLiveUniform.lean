import OrdersOldCharge
import OrdersPowerBounds

/-! # Past fees are uniformly small after fixing the program -/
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


local notation "V₂" => V₁.sources π₀
local notation "MASS" => Selection.measure i (Fin (S₀.batch G)) V₁.I P.Alphabet
local notation "X₀" => D₁.batch i b₁ V₁.V S₀.β V₁.method V₂ (P.mainLetter σ)
local notation "X₁" => D₁.batch i b₁ V₁.V S₀.β V₁.method V₂ (P.reserveLetter σ)
local notation "M₀" => D₁.leftMachine i σ Z₀.Y t₀ u₂ X₀ X₁ (V₁.timing Λ) (Tuning.depth G) ℓ
local notation "M₁" => D₁.rightMachine i σ Z₀.Y t₀ u₂ X₀ X₁ (V₁.timing Λ) (Tuning.depth G) ℓ
local notation "FEE" => D₁.extras i b₁ V₁.V S₀.β V₁.method V₂ (P.mainLetter σ)
  V₁.eps Λ (Tuning.time G) (P.reserveLetter σ)


theorem live_uniform [Nonempty P.Alphabet] (u' : ℝ) {d₁ : ℝ} (hd₁ : 0 < d₁) :
    ∀ᶠ g : ℝ in atTop, ∀ Λ : V₁.V.Display G (G^2) G g, ∀ σ : Gal(E/ℚ),
      ∀ D₁ : Config V₁.V P.translated π₀ u' (Tuning.depth G) G (G^2),
      ∀ i b₁, D₁.extras i b₁ V₁.V S₀.β V₁.method V₂
        (P.mainLetter σ) V₁.eps Λ (Tuning.time G) (P.reserveLetter σ) ≤
          Selection.measure i (Fin (S₀.batch G)) V₁.I P.Alphabet * d₁ := by
  filter_upwards [eventually_all.mpr fun σ => extras_uniform V₁.V S₀.β V₁.method V₂
    (P.mainLetter σ) V₁.eps (Tuning.time G) (P.reserveLetter σ) P.translated π₀ u'
    (Tuning.depth G) (G^2) (mul_pos V₁.I.mass_pos hd₁) G] with g hg
  intro Λ σ D₁ i b₁
  refine (hg σ Λ D₁ i b₁).trans (mul_le_mul_of_nonneg_right ?_ hd₁.le)
  have hm : (1:ℝ) ≤ S₀.batch G := (one_le_pow₀ V₁.one).trans V₁.num
  rw [Selection.measure,Fintype.card_fin]
  exact (le_mul_of_one_le_left V₁.I.mass_pos.le hm).trans (le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) V₁.I.mass_pos.le)
    (Nat.one_le_cast.mpr Fintype.card_pos))

#print axioms live_uniform
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
