import OrdersLiveUniform

/-! # The loss in the old-band estimate may be chosen after fixing the program -/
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


private theorem same_elapsed
    {D₂ : Config V₁.V P.translated π₀ u' (Tuning.depth G) G (G^2)}
    (h : D₁.pick = D₂.pick) : D₁.elapsed i V₁.V S₀.β = D₂.elapsed i V₁.V S₀.β := by
  cases D₁
  cases D₂
  cases h
  rfl

theorem live_history (u' : ℝ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ θ : ℝ in nhds 0,
      ∀ D₁ : Config V₁.V P.translated π₀ u' (Tuning.depth G) G (G^2), ∀ i,
        θ * P.history R (D₁.elapsed i V₁.V S₀.β) ≤ z := by
  have hs (j : Fin G → Fin (G^2)) (i : Fin G) :
      ∀ᶠ θ : ℝ in nhds 0, ∀ D₁ : Config V₁.V P.translated π₀ u' (Tuning.depth G) G (G^2),
        D₁.pick = j → θ * P.history R (D₁.elapsed i V₁.V S₀.β) ≤ z := by
    by_cases he : ∃ C : Config V₁.V P.translated π₀ u' (Tuning.depth G) G (G^2), C.pick = j
    · obtain ⟨C,hc⟩ := he
      have ht := (show Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0) from tendsto_id).mul_const (P.history R (C.elapsed i V₁.V S₀.β))
      simp only [zero_mul] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hz)] with θ h
      intro D₁ hd
      rw [P.same_elapsed R V₁ i D₁ (hd.trans hc.symm)]
      exact h.le
    exact Eventually.of_forall fun _ D₁ h => (he ⟨D₁,h⟩).elim
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (hs j)] with θ h
  exact fun D₁ i => h D₁.pick i D₁ rfl

#print axioms live_history
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
