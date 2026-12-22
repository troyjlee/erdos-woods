import SpectralTunedErrors
import SpectralTrialValue

/-!
# Average the actual pure and mixed charges of a chosen family
-/

set_option autoImplicit false
set_option maxHeartbeats 5000000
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
variable {P W R} {Sys : WindowPrice.System E} {U H₁ : ℝ} {l : ℕ}
    (T : P.TrialPack W R Sys U H₁ G l)
local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)
local notation "L₁" => T.config.elapsed T.i T.prog.V T.setup.β

open ReadyAt
set_option quotPrecheck false
set_option synthInstance.maxSize 4096
local notation "ν₀" => (zero_le_one.trans (tol_scale w))
local notation "𝒷" => P.tunedBundle R L H N f ε₀ (1 + Haar.tol w)
local notation "μ₀" => Selection.measure T.i (Fin (T.setup.batch G)) T.prog.I P.Alphabet
local notation "X₀" => T.picked.selection
local notation "FAC" => P.trials_factor W R T.config T.i T.prog.V T.setup.β T.prog.method
  (T.prog.sources π₀) T.prog.eps T.disp T.hm T.contest
variable {θ : ℝ} (M : W.MatrixTests U H₁ θ G)

variable {δ : ℝ} (h : W.Accuracy U H₁ θ δ G l R.shape.height)
local notation "ρ" => T.picked.selection
local notation "σ₁" => costError (Polar.rate G * (H₁/2)) (ρ).fee (ρ).error
  (Metric.Opposite.extra θ (P.fullDepth W.t₀ U) H₁ E)
local notation "D₁" => whole R.shape.height (modulusBase S) l

omit [Nonempty P.Alphabet] [Profiles] in
theorem cost_eq :
    (ρ).error + σ₁ = W.overhead U H₁ θ G l := by
  rw [costError, overhead, ← T.picked.fee_eq, ← T.picked.error_eq]
  ring

include h in
theorem discounted :
    Trial.avg univ T.run (fun t => t.pure Sys.C) ≤
      -T.width + (W.Z₀.H+1)*P.inputMass + (𝒷).base - (𝒷).correction +
        (∑ i ∈ (𝒷).scalars, ((𝒷).scalar i).product) + δ := by
  let _ : NeZero G := ⟨T.i.pos.ne'⟩
  rw [Trial.uniform T.run FAC]
  refine expect_le univ_nonempty fun σ _ => ?_
  simp only [pure_value]
  exact (W.pure_average R (ρ) σ h.tests).trans
    (add_le_add_right (T.cost_eq.trans_le h.pure) _)

#print axioms discounted

include h in
theorem flagged :
    Trial.avg univ T.run (fun t => t.reserve.increment Sys.C) ≤
      weightCount E S * P.deducted W.t₀ + (𝒷).flag + δ := by
  let _ : NeZero G := ⟨T.i.pos.ne'⟩
  rw [Trial.uniform T.run FAC]
  refine expect_le univ_nonempty fun σ _ => ?_
  simp only [mixed_value, Finset.sum_div, mul_div_assoc, expect_sum_comm, ← Finset.mul_expect]
  refine (W.mixed_average R (ρ) σ h.tests h.height).trans (add_le_add_right ?_ _)
  rw [T.cost_eq]
  exact h.mixed

#print axioms flagged

end TrialPack

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
