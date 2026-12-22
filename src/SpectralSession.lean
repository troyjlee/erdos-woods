import SpectralStageGauge
import SpectralNeutralProduct
import SpectralRemaining

/-!
# Local data for passing from stages to a panel valuation
-/

set_option autoImplicit false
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

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

def proceeds (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (t₀ : Index P.plan.process.grade → ℝ) (u x : ℝ) :=
  r.panelValue v F D (V.trace F) (2*m) x -
    Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2 *
      displacement v F (V.trace F) (Row.ratio y j) x +
    (∑ l, interaction D.Q (enumerate v F (Function.curry (P.residual l)) x)) +
    ∑ i, ((enumerate v F (Function.curry (P.blockOrders i)) x).length:ℝ) * x *
      (t₀ i / u - (u-1))

def intake (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (Ω : Band) (t₀ : Index P.plan.process.grade → ℝ) (u : ℝ) :=
  P.proceeds v D t₀ u (sample Ω)

structure Session (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (Ω : Band) (hu : 0 ≤ u) (t₀ : Index P.plan.process.grade → ℝ) (c : 𝓞 E) where
  L₀ : r.Sampled v D Ω s
  b₀ : Index P.plan.process.grade → Jet.Initial D.Q
  z : Index P.plan.process.grade → ℝ
  hz : ∀ i, 0 ≤ z i
  hc : ∀ i, (P.stages L₀ b₀ i).cost (P.Dimensions i) c ≤ Ω.lo * z i
  gap : ∀ i, ∀ k : Column P.Dimensions, k.1 < i →
    z i ≤ t₀ k.1 + (P.localFlags hu v k.1).weight k.2
  nonneg : ∀ k : Column P.Dimensions, 0 ≤ t₀ k.1 + (P.localFlags hu v k.1).weight k.2
  taps : ∀ i, ∀ k : Rows (P.Dimensions i),
    let H := P.stages L₀ b₀ i
    D.Q.w H.phase (H.base * Jet.monomial H.z k) ≤
      Ω.lo * (t₀ i + (P.localFlags hu v i).weight k)
  total : P.intake v D Ω t₀ u ≤ ∑ i, (P.stages L₀ b₀ i).cost (P.Dimensions i) 1


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
