import OrdersTrialPack
import SelectedArchivePrice
import SelectedArchiveWinner

/-! A funded calibration simultaneously satisfies all three sampling estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 15000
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
local notation "π₀" => P.reserveFee (whole R.shape.height (modulusBase S) l)

variable
    (hSys : LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    (acc : P.Accuracy R (δ/2)) (market : Market E S F R.shape)
    (hl : PowerLimits E R.shape P.paletteSize G T.ε acc.ξ acc.high)
    (hB : ModO.repConstant T.setup.β + T.B = Residue.Family.margin T.setup.β)
    (hc : ∀ σ b, T.config.extras T.i b T.prog.V T.setup.β T.prog.method
      (T.prog.sources (P.reserveFee (whole R.shape.height (modulusBase S) l))) (P.mainLetter σ)
        T.prog.eps T.disp (Tuning.time G)
        (P.reserveLetter σ) ≤ Selection.measure T.i (Fin (T.setup.batch G)) T.prog.I P.Alphabet * (δ/2))
    (hz : T.θ * P.history R (T.config.elapsed T.i T.prog.V T.setup.β) ≤ δ)
    (hs : (∑ v ∈ points E S, v.place.weight) ≤ G)
    (ha : ∀ b, Instructions.Available T.i b T.prog.V T.prog.eps T.disp
      market.L market.C T.θ T.hm)
    (hC : market.C ≤ G)
    (hG : Fintype.card P.Full * (2/(G:ℝ)^70) ≤ δ)

include hSys hd hl hB hc hz hs ha hC hG
theorem costs : Nonempty (T.Costs δ) := by
  let _ : NeZero G := ⟨T.i.pos.ne'⟩
  obtain ⟨price,allowed,hpay⟩ := P.trials_live W R T.prog T.i T.config T.disp
    T.hm T.contest acc hl hB hSys hd hc
  refine ⟨⟨price,allowed,fun {_} mt => ?_,?_,?_⟩⟩
  · exact (P.trials_prior W R T.prog T.i T.config T.disp T.hm T.contest
      T.picked mt ha market.nonneg hC hs).trans hG
  · exact hpay.trans_eq ((add_assoc _ (δ/2) (δ/2)).trans (congrArg (_ + ·) (add_halves δ)))
  · have hp := P.trials_paid W R T.config T.i T.prog.V T.setup.β T.prog.method
      (T.prog.sources π₀) T.prog.eps T.disp T.hm T.contest
    unfold prefixes run
    exact (show ∀ a b θ c : ℝ, (1-θ)*a + b ≤ c → θ*a ≤ δ → a+b ≤ c+δ from
      fun a b θ c ha hb => by linarith only [ha,hb]) _ _ _ _ hp hz

#print axioms costs
end TrialPack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
