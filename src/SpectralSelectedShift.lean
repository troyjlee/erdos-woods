import SpectralSelectedPure

/-!
# Shifted observed price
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

include M
omit [Nonempty m₀] [Profiles] in
theorem observed_flagged (hv : v ∈ points E S) (ht : |D| ≤ G) :
    X.observed (Sum.elim (P.mainLetter σ) (P.reserveLetter σ))
      (Metric.Mixed.extend (σ • stack T.Z₀.Y (P.basisMatrix (r.integralFrame v).direct)))
      (Metric.Mixed.depth (flagDepth (P.localFlags hu₀ v) U T.t₀)) ≤
      P.mixedPrediction v T.Z₀ T.t₀ (X.width / Module.finrank ℚ E) hu₀ U +
       Metric.Mixed.error P.Full E H₁ D + X.error := by
  obtain ⟨e,D₁,hD⟩ := M.main
  have hB := P.basis_det (r.integralFrame v).direct (FlagBasis.det_direct _)
  have h₁ := Metric.translate_stack_det σ T.Z₀.Y (P.basisMatrix (r.integralFrame v).direct) hB
  refine le_trans ?_ (le_of_eq (congrArg (fun x => x + Metric.Mixed.error P.Full E H₁ D + X.error) (P.read_shifted v σ T.Z₀ T.t₀ U X.width hu₀)))
  exact X.flagged_upper (P.mainLetter σ) (σ • stack T.Z₀.Y 1) (P.fullDepth T.t₀ U)
    (P.reserveLetter σ) P.fullOrder (fun _ _ _ => rfl) (P.translated_column R σ D)
    (hD σ) (M.shifted v hv) (T.shifted_order v hv M.enough) h₁
    (Metric.translated_short σ _ (M.flags v hv)) (P.main_reserve_injective σ) D ht P.fullScale_one (fun _ => rfl)

#print axioms observed_flagged
end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
