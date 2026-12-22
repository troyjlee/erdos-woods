import SelectedArchiveFinite
import SelectedArchiveStorehouse

/-! # Simultaneous portal verification at the small-prime budget -/

set_option autoImplicit false
set_option maxHeartbeats 950000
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


open Tree.Polar
variable {S : Finset ℕ} {b : P.plan.In → ℝ} (R : P.Rigged b)
  {u : ℝ} (hu : 0 ≤ u) (t₀ : Index P.plan.process.grade → ℝ)
  (D : ∀ v : FinPlace E, DualPair v.resPrime r.coeff.val.toRingHom)
  {cuts : FinPlace E → Finset ℝ}
  (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Cone WindowPrice
variable {α b₀ X₀ Z₀ : Type} [Fintype α] [Fintype b₀] [Fintype X₀] [Fintype Z₀]
    [Nonempty X₀] [Nonempty Z₀] {A₀ : Env X₀} {A₁ : Env Z₀}
    (M₀ M₁ M₂ : Machine E (A₀.prod A₁) (α × b₀) P.Packets P.Dimensions)
    {κ : ℝ} (hk : 0 < κ)
variable {D₀ G : ℕ} [Profiles] [NeZero M₀.modulus]

theorem pass_portal {G₀ : ℕ} (h : P.Reserves R hu t₀ D Y H S D₀ G₀) (hgg : G₀ ≤ G)
    (sub : ∀ v ∈ points E S, F.panelCuts v.resPrime ⊆ cuts v)
    (hG : 2 ≤ (G:ℝ)) (hH : (H:ℝ) ≤ G) (hD : 0 < D₀)
    (he : M₀.t = t₀)
    (hp : M₀.prefixDepth = (G:ℝ)^250)
    (hℓ : Real.log M₀.modulus ≤ (G:ℝ)^45)
    (hs : (G₀:ℝ) ≤ M₀.U)
    (hd : ∀ i, 0 ≤ M₀.d i ∧ M₀.d i + M₀.U ≤ (G:ℝ)^110)
    (hh : P.stocked R M₀ hk)
    (hpair : ∀ v ∈ points E S, ∀ L : ScaledModel v κ, Paired L M₀ M₁ M₂) :
    ∀ v ∈ points E S, ∃ B, ActsByBlocks B (P.localFlags hu v) ∧
      ∀ L : ScaledModel v κ, ∀ i,
        discount M₀ M₁ M₂ (P.localFlags hu v) L (Tree.Tuning.extension D₀ G)
          (P.windfallAt R H v (D v) (Y v) t₀ u) i := by

  have : NeZero (Tree.Tuning.extension D₀ G) := ⟨pow_ne_zero _ hD.ne'⟩
  intro v hv
  obtain ⟨hC,hp',hdvd⟩ := h v hv
  refine P.portal (Y v) R M₀ M₁ M₂ hk (sub v hv) (Jet.of_lifts (D v).large)
    hC (hdvd.trans (pow_dvd_pow _ (Nat.pow_le_pow_left hgg _))) he (P.stock_prefix R M₀ hk hh) (hpair v hv) (hp'.trans hs) (fun i => (hd i).1) ?_
  intro i
  rw [hp]
  exact depth_extra hG hH (hd i).2 hℓ

#print axioms pass_portal
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
