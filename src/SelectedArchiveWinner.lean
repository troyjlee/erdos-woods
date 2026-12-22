import SelectedArchiveContest
import SelectedArchiveSeason
import OrdersWavesScale
import OrdersLevelRoom

/-! # The chosen packet program meets every local contest condition -/
set_option maxHeartbeats 1800000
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

open Tree.Tiling Tree.Tiling.Palette Tree.Tuning Tree.Tuning.Program
open Cone WindowPrice Tree.Schedule Sweep Sweep.Bands
variable {l m₁ : ℕ} {u' B ε : ℝ}
    {S₀ : Setup E (modulusBase S) R.shape m₁ B ε}
    (V₁ : Program S₀ F.mesh (P.rotated R) G l)
    (i : Fin G)
    (D₁ : Config V₁.V P.translated (P.reserveFee (whole m₁ (modulusBase S) l)) u'
      (Tuning.depth G) G (G^2))
    {g : ℝ} (Λ : V₁.V.Display G (G^2) G g)
    {X : Type} [Fintype X] {Y₀ : Auxiliary.Pool X G}
    {Sys : WindowPrice.System E}
    {u₀ θ : ℝ} {m' : ℕ}
    (M : Market E S F R.shape)

theorem contest (h : P.Mature W R G) (hc : P.Mature W R ⌊u₀⌋₊)
    (hU : u₀ ≤ G) (ht : 0 < θ) (ht' : θ ≤ 1) (hm : 0 < m')
    (ha : ∀ b, Instructions.Available i b V₁.V V₁.eps Λ M.L M.C θ hm)
    (a : V₁.Picked Y₀ Λ Sys i D₁) :
    P.Contest W R D₁ i V₁.V V₁.eps Λ hm G (Tuning.depth G) u₀ θ (pitch G) := by

  have hG := V₁.strong
  have hx := (by norm_num : (10:ℝ) ≤ 12).trans hG
  refine ⟨h,hc,Nat.floor_le_of_le hU,?_,pitch_small hx,V₁.pad,a.ready.small,ht.le,ht',
    fun b => (ha b).market,fun b v hv => M.beyond v ((ha b).large _ hv)⟩
  intro j₀
  have ht : 0 ≤ Tuning.depth G := by unfold Tuning.depth; positivity
  refine ⟨(D₁.initial_range i a.hH ht (u:=Tuning.depth G + G*u') le_rfl j₀).1,?_⟩
  have hh : D₁.initial i (Tuning.depth G) j₀ ≤ 2 * Tuning.depth G :=
    (le_add_of_nonneg_right a.hH).trans (a.initial_top j₀)
  have ht' : (G:ℝ) ≤ Tuning.depth G := by
    simpa only [pow_one,Tuning.depth] using power_le V₁.one (by decide : 1 ≤ 6)
  have hp := power_le V₁.one (by decide : 7 ≤ 110)
  rw [pow_succ] at hp
  have h₃ := mul_le_mul_of_nonneg_left hG ht
  unfold Tuning.depth at *
  linarith only [hp,h₃,hh,ht',ht,hU]

#print axioms contest
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
