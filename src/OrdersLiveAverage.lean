import OrdersLiveTrial
import OrdersLivePayment
import OrdersLiveWidth

/-! Average the marker payment on a selected configuration. -/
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


open scoped BigOperators
attribute [local instance] Trial.finite Trial.nonempty Trial.blocks Trial.cells

variable (d' h' n' : ℕ) (f' : ℕ → ℝ) (frame : ℝ)
    {Sys : WindowPrice.System E} (hs : LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)

def receives (Sys : WindowPrice.System E) (T : Trial E) : Prop :=
  ∀ fee, Allowance Sys (exp (Λ.cand i b₁)) (M₀).T fee →
    Allowance Sys T.bench.κ T.bench.T fee ∧
      T.bench.κ * T.reserve.enlarged.fee =
        exp (Λ.cand i b₁) * (supplemented M₁ (Tuning.extension D G)).fee

include hl hB hs hd
theorem live_average [Nonempty P.Alphabet] {d₁ : ℝ}
    (hc : ∀ σ b₁, D₁.extras i b₁ V₁.V S₀.β V₁.method V₂
      (P.mainLetter σ) V₁.eps Λ (Tuning.time G) (P.reserveLetter σ) ≤ MASS * d₁)
    (run : Gal(E/ℚ) × Fin (G^2) × Fin (G^40) → Trial E)
    (hf : ∀ x, (run x).factor = Trial.weight Gal(E/ℚ) (Fin (G^2)) (Fin (G^40)) MASS)
    (hr : ∀ σ b₁ k, P.receives R V₁ i b₁ D₁ Λ σ Z₀ t₀ u₂ (positions D G k) Sys
      (run (σ,b₁,k))) :
    ∃ price,
      (∀ x ∈ univ, Allowance Sys (run x).bench.κ (run x).bench.T (price x)) ∧
      Trial.outlay univ run price ≤
        (meanResidual E π₀ G (S₀.base G) (positions D G) / Module.finrank ℚ E) * P.inputMass +
        (P.history R L₁ + (𝔼 k, log (positions D G k)) * P.inputMass) +
        (∑ j, (P.bundle R d' h' n' f' frame).leaves j) + δ' + d₁ := by
  have hG : 0 < G := i.pos
  let _ : NeZero G := ⟨hG.ne'⟩
  rw [← P.live_price R V₁ i D₁ (positions D G) d' h' n' f' frame]
  have hm : (1:ℝ) ≤ S₀.batch G := (one_le_pow₀ V₁.one).trans V₁.num
  have hw : 0 < MASS := by
    unfold Selection.measure
    rw [Fintype.card_fin]
    have hi := V₁.I.mass_pos
    positivity
  refine Trial.cost_bound run hf hw ?_
  rintro ⟨σ,b₁,k⟩
  obtain ⟨fee,ha,hc⟩ := P.live_payment R V₁ i b₁ D₁ Λ σ Z₀ t₀ u₂ (positions D G k)
    acc hl hB d' h' n' f' frame hs hd (hc σ b₁) (Tuning.extension D G)
  obtain ⟨ha',he⟩ := hr σ b₁ k fee ha
  exact ⟨fee,ha',by rw [he]; exact hc⟩

#print axioms live_average
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
