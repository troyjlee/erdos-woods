import SpectralStageArea

/-!
# A lower bound for the sum of stage costs at the unit clearing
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

variable (hb : P.Starts b₀ Ω t₀ u)
local notation "main₀" => Index.main P.plan.process.grade
local notation "scalar₀" => Index.scalar P.plan.process.grade
local notation "x₀" => (sample Ω:ℝ)
local notation "q₀" => Row.ratio y j

def deductionAt (v : FinPlace E) (Ω : Band) (t₀ : Index P.plan.process.grade → ℝ)
    (u : ℝ) (i : Index P.plan.process.grade) :=
  ((enumerate v F (Function.curry (P.blockOrders i)) (sample Ω)).length:ℝ) * (sample Ω:ℝ) *
    (t₀ i / u - (u-1))

include hb

theorem symmetric_intake (hΩ : 1 ≤ x₀) (h : F.Enough (V.trace F)) :
    r.panelValue v F D (V.trace F) (2*m) x₀ -
      Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2 * displacement v F (V.trace F) q₀ x₀ +
      P.deductionAt v Ω t₀ u main₀ ≤ (P.stages L₀ b₀ main₀).cost (2*m) 1 := by
  let G := L₀.symmetric F (V.trace F) (2*m) (b₀ main₀)
  let w := Symmetric.rank (2*m) * (↑(2*m:ℕ) * (traces v F (V.trace F) x₀).length)
  have hw : G.mass (2*m) = w := main_area (r:=r) (v:=v) hΩ h
  have hw₀ : 0 ≤ w := by unfold w Symmetric.rank; positivity
  have hx : r.panelValue v F D (V.trace F) (2*m) x₀ ≤
      Jet.expense D.Q G.turned G.main G.offset G.x (2*m) :=
    L₀.charge F (V.trace F) (2*m) (b₀ main₀) h (even_two_mul m) hΩ
  change _ ≤ G.cost (2*m) 1
  rw [unscaled (D:=D),hw,deductionAt,P.main_size]
  apply le_trans _ (add_le_add hx (mul_le_mul_of_nonneg_left (hb main₀).1 hw₀))
  rw [startPrice,P.bias_main,displacement]
  unfold w
  exact le_of_eq (by ring)

theorem scalar_intake (l : P.plan.Out) :
    interaction D.Q (enumerate v F (Function.curry (P.residual l)) x₀) +
      P.deductionAt v Ω t₀ u (scalar₀ l) ≤ (P.stages L₀ b₀ (scalar₀ l)).cost 0 1 := by
  let L := enumerate v F (Function.curry (P.residual l)) x₀
  change _ ≤ ((b₀ (scalar₀ l)).scalar L).cost 0 1
  rw [Jet.Initial.scalar_cost,deductionAt,P.scalar_orders]
  simp only [map_one,D.Q.w_one,List.map_const',List.sum_replicate,nsmul_eq_mul,mul_zero,add_zero]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb (scalar₀ l)).1 (Nat.cast_nonneg L.length))
  rw [startPrice,P.bias_scalar]
  unfold L
  exact le_of_eq (by ring)

theorem stage_intake (hΩ : 1 ≤ x₀) (h : F.Enough (V.trace F)) :
    P.intake v D Ω t₀ u ≤ ∑ i, (P.stages L₀ b₀ i).cost (P.Dimensions i) 1 := by
  change r.panelValue v F D (V.trace F) (2*m) x₀ -
    Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2 * displacement v F (V.trace F) q₀ x₀ + (∑ l, interaction D.Q
    (enumerate v F (Function.curry (P.residual l)) x₀)) +
    ∑ i, P.deductionAt v Ω t₀ u i ≤ _
  have split (a : Index P.plan.process.grade → ℝ) :
      (∑ i, a i) = a main₀ + ∑ l, a (scalar₀ l) := by
    rw [← Equiv.sum_comp (Index.forget P.plan.process.grade).symm,Fintype.sum_option]
    rfl
  rw [split (P.deductionAt v Ω t₀ u),split (fun i => (P.stages L₀ b₀ i).cost _ 1),
    add_add_add_comm,← sum_add_distrib]
  exact add_le_add (P.symmetric_intake L₀ b₀ t₀ hb hΩ h)
    (sum_le_sum fun l _ => P.scalar_intake L₀ b₀ t₀ hb l)

#print axioms stage_intake


end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
