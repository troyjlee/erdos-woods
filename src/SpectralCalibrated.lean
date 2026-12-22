import SpectralCalibration

/-!
# Uniform calibrated trials at arbitrary positive tolerance
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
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

variable {S : Finset ℕ} {w : ℕ} {ε : ℝ}
local notation "q₀" => Row.ratio y j

open ErdosWoods.Comparison.Orders.Metric (prior rowOrder)
namespace ReadyAt
variable {P} (T : P.ReadyAt S w L H N f ε)
local notation "hu₀" => (le_trans zero_le_one (tol_scale w))
local notation "u₀" => (1 + Haar.tol w)

open WindowPrice
variable [Profiles] (Sys : WindowPrice.System E)

include T in
theorem trial_bound (hSys : Cascade.LiteralRule Sys)
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E) :
    P.TrialBound S w L H N f ε Sys := by
  intro a b R δ hδ
  let _ : Nonempty P.Alphabet := ⟨P.mainLetter 1 (.inr ⟨Index.main _,0⟩)⟩
  obtain ⟨u,hu,hh⟩ := ((P.mature T R).and
    (tendsto_natCast_atTop_atTop.eventually T.eventually_headroom)).exists
  have hu' : P.Mature T R ⌊(u:ℝ)⌋₊ := by simpa using hu
  have hn : (0:ℝ) ≤ u := by positivity
  obtain ⟨θ,hθ⟩ := T.accuracy hn le_rfl hh hδ R.shape.height
  obtain ⟨l,⟨ha,he⟩,X,⟨c⟩⟩ := P.trial_pack T R Sys hSys hd hu' hn
    (hθ.and (TrialPack.extension_le P T R Sys u u hδ)) hδ
  exact ⟨X.calibration hδ ha c (he X)⟩

#print axioms trial_bound
end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
