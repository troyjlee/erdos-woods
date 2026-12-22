import SpectralMatrixTests
import SpectralTranslatedPlacement

/-!
# The two pure readings of a translated packet
-/

set_option autoImplicit false
set_option maxHeartbeats 3800000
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
theorem observed_base :
    P.purePrediction T.Z₀ T.t₀ (X.width / Module.finrank ℚ E) U -
      costError (Polar.rate G * (H₁/2)) X.fee X.error (Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E)
      ≤ X.observed (P.mainLetter σ) (σ • stack T.Z₀.Y 1) (P.fullDepth T.t₀ U) := by
  obtain ⟨e,D₁,hD⟩ := M.main
  refine le_trans (le_of_eq (congrArg (· - _) (P.read_pure σ T.Z₀ T.t₀ U X.width e).symm)) ?_
  exact X.base_lower (P.mainLetter σ) (σ • stack T.Z₀.Y 1) (P.fullDepth T.t₀ U)
    (P.auxLetter σ) lengths P.fullOrder (P.translatedPlacement R σ V₀ p₀ G)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (P.aux_main_injective σ)
    (P.translated_column R σ D) (P.total_scale e) M.base (hD σ)

omit [Nonempty m₀] [Profiles] in
theorem observed_reduced :
    X.observed (P.mainLetter σ) (σ • stack T.Z₀.Y 1)
      (P.fullDepth (T.t₀ - P.savedDepth hu₀) U) ≤
      P.purePrediction T.Z₀ (T.t₀ - P.savedDepth hu₀) (X.width / Module.finrank ℚ E) U + X.error := by
  obtain ⟨e,D₁,hD⟩ := M.main
  refine le_trans ?_ (le_of_eq (congrArg (· + X.error) (P.read_pure σ T.Z₀ (T.t₀ - P.savedDepth hu₀) U X.width e)))
  have ho := P.ordinary_order _ U (M.enough.reduced T) T.reduced_order
  apply X.reduced_upper (P.mainLetter σ) (σ • stack T.Z₀.Y 1) (P.fullDepth T.t₀ U)
    lengths P.fullOrder (P.translated_column R σ D) (hD σ) M.reduced ho
    (P.main_injective σ) (P.translatedPerm σ e) _ (P.translated_charges R σ e)
  exact fun i l => ⟨(l⁻¹*σ,i),funext (P.rotated_order R σ i l),rfl⟩

#print axioms observed_base
#print axioms observed_reduced

end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
