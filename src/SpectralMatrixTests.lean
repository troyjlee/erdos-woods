import SpectralTranslatedReadings

/-!
# Simultaneous readiness of all translated matrices on the chosen depth scale
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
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


scoped instance rowPriority (P : V.Presentation r F (frequencyCost F) n p) :
    LinearOrder P.Full := rowOrder P.Packets P.Dimensions

structure MatrixTests (U H₁ θ : ℝ) (G : ℕ) : Prop where
  hu : 0 ≤ U
  le : U ≤ H₁
  enough : T.headroom U
  main : ∃ (e : Board E F → P.Internal) (D : Board E F → Matrix P.Full P.Full (𝓞 E)),
    ∀ σ : Gal(E/ℚ), Admissible (σ • stack T.Z₀.Y 1) P.fullScale P.fullOrder
      (fun x => P.reassign x (e x)) (fun x => σ • D x) (P.fullDepth T.t₀ U) H₁ θ G
  flags : ∀ v ∈ points E S,
    Short (stack T.Z₀.Y (P.basisMatrix (r.integralFrame v).direct)) (exp ((G:ℝ)^4))

theorem matrix_tests (hu : 0 ≤ U) (hle : U ≤ H₁) (hh : T.headroom U) (hθ : 0 < θ) :
    ∀ᶠ G in atTop, T.MatrixTests U H₁ θ G := by
  obtain ⟨e,D,hD⟩ := P.graph_bases T.Z₀
  have hm : (stack T.Z₀.Y 1).det = 1 := Metric.stack_any_det T.Z₀.Y
  have ho := P.ordinary_order T.t₀ U (hh.base T) T.base_order
  have hr := Metric.admissible_translates _ _ _ _ _ _ H₁ θ hm P.fullScale_pos hD ho hθ
  have hf : ∀ᶠ G : ℕ in atTop, ∀ v ∈ points E S,
      Short (stack T.Z₀.Y (P.basisMatrix (r.integralFrame v).direct)) (exp ((G:ℝ)^4)) :=
    (points E S).eventually_all.mpr fun _ _ => Metric.short_eventually _
  filter_upwards [hr,hf] with G hg hk
  exact ⟨hu,hle,hh,⟨e,D,hg⟩,hk⟩

namespace MatrixTests
variable {T} (A₀ : T.MatrixTests U H₁ θ G)

include A₀ in
theorem base (i : P.Full) : P.fullDepth T.t₀ U i ∈ Set.Icc 0 H₁ := by
  cases i with
  | inl => exact ⟨A₀.hu,A₀.le⟩
  | inr j => exact ⟨T.hn j.1,(A₀.enough.base T j.1).trans A₀.le⟩

include A₀ in
theorem reduced (i : P.Full) :
    P.fullDepth (T.t₀ - P.savedDepth hu₀) U i ∈ Set.Icc 0 H₁ := by
  cases i with
  | inl => exact ⟨A₀.hu,A₀.le⟩
  | inr j => exact ⟨T.reduced_nonneg j.1,(A₀.enough.reduced T j.1).trans A₀.le⟩

include A₀ in
theorem shifted (hv : v ∈ points E S) (i : P.Full) :
    Tree.Polar.flagDepth (P.localFlags hu₀ v) U T.t₀ i ∈ Set.Icc 0 H₁ := by
  cases i with
  | inl => exact ⟨A₀.hu,A₀.le⟩
  | inr j => exact ⟨T.shifted_nonneg v hv j,(A₀.enough.shift v T hv j).trans A₀.le⟩

end MatrixTests

#print axioms matrix_tests
end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
