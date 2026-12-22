import OrdersTrialPack
import SelectedArchiveExpand

/-! # The average cost of extending the reserve archive -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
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
local notation "μ₀" => Selection.measure T.i (Fin (T.setup.batch G)) T.prog.I P.Alphabet

theorem growth_limit :
    Trial.avg univ T.run (fun t => t.reserve.growth Sys.C) ≤
      weightCount E S * Program.reserve E P.Alphabet G l := by
  have : NeZero G := ⟨T.i.pos.ne'⟩
  have hm : 0 < μ₀ := by unfold Selection.measure; have := T.prog.I.mass_pos; positivity
  have hw : 0 ≤ weightCount E S := sum_nonneg fun v _ => v.place.weight_pos.le
  have hf : ∀ x, (T.run x).factor =
      Trial.weight Gal(E/ℚ) (Fin (G^2)) (Fin (G^40)) μ₀ := fun _ => rfl
  rw [Trial.uniform T.run hf]
  refine expect_le univ_nonempty fun σ _ => expect_le univ_nonempty fun b _ => ?_
  simp_rw [T.growth_added]
  rw [←expect_div,←mul_expect,div_le_iff₀ hm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (T.added_le σ b) hw

variable (P W R Sys U H₁)
theorem extension_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ T : P.TrialPack W R Sys U H₁ (l^8) l,
      Trial.avg univ T.run (fun t => t.reserve.growth Sys.C) ≤ δ := by
  have hw : 0 ≤ weightCount E S := sum_nonneg fun v _ => v.place.weight_pos.le
  have hs : 0 < weightCount E S + 1 := by positivity

  filter_upwards [Program.reserve_le E P.Alphabet (div_pos hδ hs)] with l hl
  intro T
  refine T.growth_limit.trans ((mul_le_mul_of_nonneg_left hl hw).trans ?_)
  rw [←mul_div_assoc,div_le_iff₀ hs]
  nlinarith only [hδ]

#print axioms growth_limit
#print axioms extension_le
end TrialPack
end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
