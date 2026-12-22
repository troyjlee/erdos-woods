import SelectedArchiveDispatch
import SelectedArchiveMean
import SpectralReadyAt

/-! # All large scales supply the prerequisites for a local trial -/
set_option maxHeartbeats 1400000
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

variable {S : Finset ℕ} {w : ℕ} {ε₀ : ℝ}
open ErdosWoods.Comparison.Orders.Tree Tree.Archive Tree.Tiling.Palette.Instructions
variable (W : P.ReadyAt S w L H N f ε₀)
  {a b : ℝ} (R : V.Split r F S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) a b)
  {G : ℕ}


structure Mature (G : ℕ) : Prop where
  scale : 2 ≤ (G:ℝ)
  data : (W.H₀:ℝ) ≤ G
  max : Active.halfPower R.shape ≤ G
  stage : ∀ i, W.t₀ i + 1 ≤ G
  cover : (3:ℝ)^R.shape.height ≤ G
  local_price : deep (P.fullAllocation R) S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w) G
  portal : P.Reserves W.Z₀ (zero_le_one.trans (tol_scale w)) W.t₀ (r.paired)
    (fun v => F.refineAt (Row.ratio y j) v w) W.H₀ S (modulusBase S) G


theorem mature : ∀ᶠ G in atTop, P.Mature W R G := by
  have hp := P.reserves_eventually W.Z₀ (zero_le_one.trans (tol_scale w)) W.t₀
    r.paired (fun v => F.refineAt (Row.ratio y j) v w) W.ha W.hc W.hw (fun _ hp => modulus_dvd hp) W.hs
  have hl := deep_eventually (P.fullAllocation R) S (fun v => (r.paired v).Q)
    (fun v => F.refineAt (Row.ratio y j) v w)
  have high (t : ℝ) : ∀ᶠ G : ℕ in atTop, t ≤ G :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)
  filter_upwards [high 2,high W.H₀,high (Active.halfPower R.shape),
    eventually_all.mpr fun i => high (W.t₀ i + 1), high (3^R.shape.height),hl,hp] with
    G h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

include W in
theorem modulus_gt_one : 1 < modulusBase S := by
  refine modulus_gt W.pr ?_
  refine ⟨2,W.sub (support_sub s y ?_)⟩
  by_contra h
  exact (by decide : ¬5 ≤ 2) (large_outside W.hy.positive Nat.prime_two h)

#print axioms mature
#print axioms modulus_gt_one
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
