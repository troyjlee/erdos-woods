import SpectralMixedAverage
import OrdersSelectionError
import SelectedArchiveMature

/-!
# The two errors after choosing the matrix tolerance
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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


open ErdosWoods.Comparison.Orders.Tree Tree.Tuning Tree.Polar Tree.Archive
variable {δ : ℝ}

def overhead (U H₁ θ : ℝ) (G l : ℕ) :=
  selectionError E P.Alphabet H₁ G l + 6 * selectionError E P.Alphabet H₁ G l +
    2 * selectionFee E P.Full H₁ G l + Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E

def flagOverhead (U H₁ θ : ℝ) (G l : ℕ) (m₁ : ℕ) :=
  weightCount E S * (T.overhead U H₁ θ G l +
    Metric.Mixed.error P.Full E H₁ (whole m₁ (modulusBase S) l))

theorem overhead_limit (U H₁ θ : ℝ) :
    Tendsto (fun l : ℕ => T.overhead U H₁ θ (l^8) l) atTop
      (𝓝 (Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E)) := by
  have e := selectionError_tendsto E P.Alphabet H₁
  have g := selectionFee_tendsto E P.Full H₁
  simpa [overhead] using (((e.add (e.const_mul 6)).add (g.const_mul 2)).add_const
    (Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E))

theorem tolerance (U H₁ : ℝ) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E < δ ∧
      weightCount E S * Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E < δ := by
  have hc : Continuous (fun θ => Metric.Opposite.extra θ (P.fullDepth T.t₀ U) H₁ E) := by
    unfold Metric.Opposite.extra Metric.credits
    fun_prop
  have h := hc.continuousWithinAt (x:=0) (s:=Set.Ioi (0:ℝ)) |>.tendsto
  simp only [Metric.Opposite.extra,Metric.credits,mul_zero,sum_const_zero] at h
  have h' := h.const_mul (weightCount E S)
  rw [mul_zero] at h'
  exact (eventually_mem_nhdsWithin.and
    ((h.eventually (gt_mem_nhds hδ)).and (h'.eventually (gt_mem_nhds hδ)))).exists


structure Accuracy (U H₁ θ δ : ℝ) (G l m₁ : ℕ) : Prop where
  tests : T.MatrixTests U H₁ θ G
  height : |whole m₁ (modulusBase S) l| ≤ G
  pure : T.overhead U H₁ θ G l ≤ δ
  mixed : T.flagOverhead U H₁ θ G l m₁ ≤ δ

theorem accuracy (hu : 0 ≤ U) (hle : U ≤ H₁) (hh : T.headroom U) (hδ : 0 < δ)
    (m₁ : ℕ) :
    ∃ θ : ℝ, ∀ᶠ l : ℕ in atTop, T.Accuracy U H₁ θ δ (l^8) l m₁ := by
  obtain ⟨θ,hθ,ha,hb⟩ := T.tolerance U H₁ hδ
  refine ⟨θ,?_⟩
  have hx := T.overhead_limit U H₁ θ
  have hd := P.modulus_gt_one T
  have hy := (hx.add (mixedError_tendsto E P.Full H₁ m₁ hd)).const_mul (weightCount E S)
  rw [add_zero] at hy
  have hm := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0) : Tendsto (fun l : ℕ => l^8) atTop atTop)
  filter_upwards [hm.eventually (T.matrix_tests hu hle hh hθ),
    whole_limit m₁ (modulusBase S),hx.eventually (gt_mem_nhds ha),hy.eventually (gt_mem_nhds hb)]
    with l hM hh' h₁ h₂
  exact ⟨hM,by rw [abs_of_nonneg (whole_nonneg hd)]; exact hh',h₁.le,h₂.le⟩

#print axioms tolerance
#print axioms accuracy
end ReadyAt


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
