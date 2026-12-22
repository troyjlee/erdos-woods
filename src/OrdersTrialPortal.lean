import OrdersTrialCost

/-! Transfer the selected overlap credit to the last calibration inequality. -/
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
variable [Profiles] [Nonempty P.Alphabet]

namespace TrialPack
attribute [local instance] batch Trial.finite Trial.nonempty Trial.blocks Trial.cells
variable {P W R} {Sys : WindowPrice.System E} {U H₁ δ : ℝ} {l : ℕ}
    (T : P.TrialPack W R Sys U H₁ G l)

local notation "ℬ" => P.tunedBundle R L H N f ε₀ (1 + Haar.tol w)

/-- Uniformly in the chosen program, the full signed portal is covered before slack. -/
theorem portal_exact :
    (ℬ).lhs + weightCount E S * P.deducted W.t₀ + (W.Z₀.H+1) * P.inputMass -
      (ℬ).det - (ℬ).frame + (∑ i ∈ (ℬ).packets, ((ℬ).order i).product) -
      (∑ i ∈ (ℬ).packets, ((ℬ).order i).contact) ≤
      Trial.avg univ T.run (fun X => X.reserve.common) := by
  let _ : NeZero G := ⟨T.i.pos.ne'⟩
  exact (W.secured R).trans_eq (P.trials_overlap W R T.config T.i T.prog.V
    T.setup.β T.prog.method (T.prog.sources (P.reserveFee
      (whole R.shape.height (modulusBase S) l))) T.prog.eps T.disp T.hm T.contest).symm

theorem portal (hδ : 0 ≤ δ) :
    (ℬ).lhs + weightCount E S * P.deducted W.t₀ + (W.Z₀.H+1) * P.inputMass -
      (ℬ).det - (ℬ).frame + (∑ i ∈ (ℬ).packets, ((ℬ).order i).product) -
      (∑ i ∈ (ℬ).packets, ((ℬ).order i).contact) ≤
      Trial.avg univ T.run (fun X => X.reserve.common) + δ :=
  T.portal_exact.trans (le_add_of_nonneg_right hδ)

#print axioms portal
end TrialPack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
