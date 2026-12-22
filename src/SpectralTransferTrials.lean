import SpectralReadyExists
import SelectedCascadeExists
import SpectralDiscriminant

/-!
# Reducing row transfer to a joint calibration of the chosen trials
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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

variable {P}

def TrialBound (P : V.Presentation r F (frequencyCost F) n p)
    (S : Finset ℕ) (w L H N : ℕ) (f : ℕ → ℝ) (ε : ℝ) (W : WindowPrice.System E) :=
  ∀ {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt q₀ v w) a b), ∀ δ : ℝ, 0 < δ →
      Nonempty (JointCalibration (P.tunedBundle R L H N f ε (1 + Haar.tol w)) W δ)

theorem TrialBound.priced {W : WindowPrice.System E} (h : P.TrialBound S w L H N f ε W) :
    P.PricedPanels S L H N f ε w := by
  intro a b R
  exact P.priced_of_tuned R _ (joint_filtered (P:=W) (h R))

end Presentation
end Settings

open Settings Settings.Presentation

theorem transfer_by_trials (s : Size)
    (build : ∀ [Profiles] (W : WindowPrice.System E), Cascade.LiteralRule W → ∀
      {A F : Layout s} {t : A.Piece → ℕ} {m K d Z C n p w L H N : ℕ}
      {S : Finset ℕ} {f : ℕ → ℝ} {ε : ℝ}
      {V : Settings A t m K d Z C} (P : V.Presentation r F (frequencyCost F) n p),
      localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E →
      F.Narrow → P.ReadyAt S w L H N f ε → P.TrialBound S w L H N f ε W) :
    r.Transfer s := by
  have := Cone.costs
  have := bose
  have := profiles
  obtain ⟨W,hW⟩ := Cascade.exists_literal E
  intro hy A t B K C F n D H N f ho ε he
  filter_upwards [room_eventually r A t B K C F n he] with m hr
  intro hm p d Z V P hV hf h
  filter_upwards [P.ready_at hy hm hf h (hr p d Z V P hV),eventually_different E] with S hs hd
  obtain ⟨w,⟨T⟩⟩ := hs
  exact ⟨w,TrialBound.priced (W:=W) (build W hW P hd ho.narrow T)⟩

#print axioms transfer_by_trials
end ErdosWoods.Comparison.Orders.Radicals
