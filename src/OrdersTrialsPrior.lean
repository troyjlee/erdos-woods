import OrdersTrialDepth
import OrdersTrialLive
import SpectralMatrixTests

/-! The prior shortfall averaged over the funded trials for a fixed program. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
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

    {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}

open Tree.Tiling Tree.Tiling.Palette Tree.Polar
open Cone WindowPrice Tree.Schedule Sweep Sweep.Bands
open Tree.Tuning Tree.Tuning.Program Polar Cascade
open scoped BigOperators
variable {l m₁ : ℕ} {H₁ U B ε : ℝ}
    {S₀ : Setup E (modulusBase S) R.shape m₁ B ε}
    (V₁ : Program S₀ F.mesh (P.rotated R) G l)
    (i : Fin G)
    (D₁ : Config V₁.V P.translated (P.reserveFee (whole m₁ (modulusBase S) l)) H₁
      (Tuning.depth G) G (G^2))
    {g : ℝ} (Λ : V₁.V.Display G (G^2) G g) {m' : ℕ} (hm : 0 < m') {θ : ℝ}
    [Profiles] [Nonempty P.Alphabet] [Nonempty (Fin (S₀.batch G))]
    (T : P.Contest W R D₁ i V₁.V V₁.eps Λ hm G (Tuning.depth G) U θ (pitch G))

local notation "π₀" => P.reserveFee (whole m₁ (modulusBase S) l)
local notation "L₁" => D₁.elapsed i V₁.V S₀.β
local notation "V₂" => V₁.sources π₀
local notation "MASS" => Selection.measure i (Fin (S₀.batch G)) V₁.I P.Alphabet
local notation "MOD" => positions (modulusBase S) G
local notation "RUN" => P.trials W R D₁ i V₁.V S₀.β V₁.method V₂ V₁.eps Λ hm T
local notation "FAC" => P.trials_factor W R D₁ i V₁.V S₀.β V₁.method V₂ V₁.eps Λ hm T


variable {Sys : WindowPrice.System E} {pool : Auxiliary.Pool P.Full G}
    (chosen : V₁.Picked pool Λ Sys i D₁)
    {θ' : ℝ} (mt : W.MatrixTests U H₁ θ' G)
    {a₁ c₁ : ℝ} (ha : ∀ b₁, Instructions.Available i b₁ V₁.V V₁.eps Λ a₁ c₁ θ hm)
    (hc : 0 ≤ c₁) (hc' : c₁ ≤ G)
    (hs : (∑ v ∈ points E S, v.place.weight) ≤ G)

include chosen mt ha hc hc' hs
theorem trials_prior :
    Trial.avg univ (RUN) (fun t => t.prior Sys.C) ≤ Fintype.card P.Full * (2/(G:ℝ)^70) := by
  refine V₁.prior_average (α:=P.Alphabet) hm i Λ RUN Sys FAC (points E S) hs
    (fun b => P.clean_places W R D₁ i b V₁.V V₁.eps Λ hm T)
    ha hc hc' T.ready.max (Fintype.card P.Full) ?_
  intro σ b k
  have hf := P.ready_funds W R D₁ i b V₁.V S₀.β V₁.method V₂ V₁.eps Λ hm σ k T
  refine chosen.prior_incurred (P.mainLetter σ) (P.reserveLetter σ) σ W.Z₀.Y W.t₀ U b k
    _ _ (fun j => (mt.base j).2) ?_ rfl rfl hf _ _
  intro v hv
  exact ⟨fun j => (mt.shifted v hv j).2, _, P.basis_acts
    (zero_le_one.trans (tol_scale w)) v⟩

#print axioms trials_prior
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
