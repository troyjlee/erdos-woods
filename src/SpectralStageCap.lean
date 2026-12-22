import SpectralHistoryUpper
import SpectralStageTaps

/-!
# An upper bound for the fixed part of each stage cost
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

open Haar (sample sampleShift)
variable {v} {D : DualPair v.resPrime r.coeff.val.toRingHom} {Ω : Band}
    (L₀ : r.Sampled v D Ω s)
    (b₀ : Index P.plan.process.grade → Jet.Initial D.Q)
    {i : ℕ} {I : F.Piece} (g : Gal(E/ℚ))

open ErdosWoods.Comparison.Orders.Symmetric (interaction)
variable (t₀ : Index P.plan.process.grade → ℝ) {u : ℝ} (hu : 0 ≤ u) (c : 𝓞 E)

local notation "main₀" => Index.main P.plan.process.grade
local notation "scalar₀" => Index.scalar P.plan.process.grade
local notation "x₀" => (sample Ω:ℝ)
local notation "q₀" => Row.ratio y j
variable (hΩ : (sample Ω:ℝ) ∈ Set.Ico (1:ℝ) v.resPrime.val) (h : F.Enough (V.trace F))

def mainCap (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (c : 𝓞 E) (x : ℝ) :=
  let L := enumerate v F (r.primaries F) x
  let T := traces v F (V.trace F) x
  let n₀ := 2*m
  J n₀ * (interaction D.Q L + r.peakDepth v F D (r.primaries F) x - interaction D.Q L / 2) +
    Symmetric.rank n₀ * (n₀:ℝ)^2 *
      (interaction D.Q T + r.peakDepth v F D (fun _ I => V.trace F I) x) +
    Jet.prefixLoss D.Q L (enumerate v F (r.offsets F (V.trace F) n₀) x) n₀ (D.Q.of c)

def capAt (v : FinPlace E) (D : DualPair v.resPrime r.coeff.val.toRingHom)
    (c : 𝓞 E) (i : Index P.plan.process.grade) (x : ℝ) :=
  Option.elim (Index.forget _ i) (mainCap (r:=r) (F:=F) (V:=V) v D c x)
    (fun l =>
      let L := enumerate v F (Function.curry (P.residual l)) x
      interaction D.Q L + (L.map (fun s => D.Q.w s (D.Q.of c))).sum)

def massAt (v : FinPlace E) (i : Index P.plan.process.grade) (x : ℝ) :=
  ((enumerate v F (Function.curry (P.blockOrders i)) x).length:ℝ)

include hΩ h in
theorem main_cap :
    (P.stages L₀ b₀ main₀).cost (2*m) c ≤
      P.capAt v D c main₀ x₀ + P.massAt v main₀ x₀ * (b₀ main₀).price := by
  let G := L₀.symmetric F (V.trace F) (2*m) (b₀ main₀)
  have hw : G.mass (2*m) = P.massAt v main₀ x₀ :=
    (main_area (r:=r) (v:=v) hΩ.1 h).trans (P.main_size x₀).symm
  have hp := r.request_perm v F hΩ.1
  have hc : Jet.prefixLoss D.Q G.main G.offset (2*m) (D.Q.of c) =
      Jet.prefixLoss D.Q (enumerate v F (r.primaries F) x₀) G.offset (2*m) (D.Q.of c) := by
    unfold Jet.prefixLoss
    rw [show G.main = r.requests v s x₀ from rfl,(hp.map _).sum_eq]
  change G.cost (2*m) c ≤
    mainCap (r:=r) (F:=F) (V:=V) v D c x₀ + P.massAt v main₀ x₀ * D.Q.w G.phase G.base
  rw [Jet.Stage.cost,hw,hc,add_right_comm]
  apply add_le_add_left
  dsimp only [mainCap]
  apply add_le_add_left
  change Jet.expense D.Q (r.tappedAt v D (sampleShift q₀ v.resPrime Ω) s)
    (r.requests v s x₀) (enumerate v F (r.offsets F (V.trace F) (2*m)) x₀) L₀.x (2*m) ≤ _
  rw [r.expense v F (V.trace F) (2*m) h (even_two_mul m) hΩ.1,interaction_perm D.Q hp]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub (L₀.upper F (b₀ main₀) hΩ) le_rfl)
      (by unfold J; positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (r.below_peak v F D (fun _ I => V.trace F I) hΩ.2.le (sampleShift q₀ v.resPrime Ω)))
      (by unfold Symmetric.rank; positivity))

include hΩ h in
theorem stage_cap (i : Index P.plan.process.grade) :
    (P.stages L₀ b₀ i).cost (P.Dimensions i) c ≤
      P.capAt v D c i x₀ + P.massAt v i x₀ * (b₀ i).price := by
  change Option P.plan.Out at i
  cases i with
  | none => exact P.main_cap L₀ b₀ c hΩ h
  | some l =>
    let L := enumerate v F (Function.curry (P.residual l)) x₀
    change ((b₀ (scalar₀ l)).scalar L).cost 0 c ≤
      interaction D.Q L + (L.map (fun s => D.Q.w s (D.Q.of c))).sum +
        P.massAt v (scalar₀ l) x₀ * (b₀ (scalar₀ l)).price
    rw [Jet.Initial.scalar_cost,massAt,P.scalar_orders,add_right_comm]

#print axioms stage_cap


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
