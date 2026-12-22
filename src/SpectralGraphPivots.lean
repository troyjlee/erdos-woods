import SpectralGraphAssign

/-!
# Simultaneous graph pivots for the pure comparison

Each board cell has a fixed permutation. The witnesses are integral and
independent of the prime scale, so a single threshold suffices for all cells.
-/

set_option autoImplicit false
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
open Filtration.Lift
open ErdosWoods.Comparison.Orders.Metric (predecessors stack)
variable {b' : P.plan.In → ℝ} (Z₀ : P.Rigged b')

def ValidPivots (x : Board E F) (e : P.Internal) (G : ℝ) : Prop :=
  ∀ i, P.fullOrder x (P.reassign x e i) ≠ 0 →
    ∃ (z : P.Full → 𝓞 E) (d : 𝓞 E), d ≠ 0 ∧ |(Algebra.norm ℤ d:ℝ)| < exp (G^6) ∧
      (∀ j, j ∉ predecessors P.Packets P.Dimensions i → z j = 0) ∧
      ∀ k, P.fullOrder x k < P.fullOrder x (P.reassign x e i) →
        d * stack Z₀.Y 1 i k = ∑ j, z j * stack Z₀.Y 1 j k

theorem cell_pivots (x : Board E F) :
    ∃ e, ∀ᶠ G in atTop, P.ValidPivots Z₀ x e G := by
  obtain ⟨u,_,hu⟩ := P.clear_all Z₀
  let L := (hu x).some.data
  choose e he using fun i => L.block_hits i (P.rho_stencils x i)
  refine ⟨e,eventually_all.mpr fun i => ?_⟩
  rcases i with l|⟨i,k⟩
  · exact Eventually.of_forall fun _ hn => (hn (P.reassign_packet x e l)).elim
  simp only [P.reassign_column]
  by_cases hk : P.vector x ⟨i,e i k⟩ = 0
  · exact Eventually.of_forall fun _ hn => (hn hk).elim
  obtain ⟨w,hw⟩ := he i k (Nat.pos_of_ne_zero hk)
  have hG : Tendsto (fun G : ℝ => exp (G^6)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 6 ≠ 0))
  filter_upwards [hG.eventually (eventually_gt_atTop
    |(Algebra.norm ℤ (through Z₀.Y w ⟨i,k⟩):ℝ)|)] with G h
  exact fun _ => ⟨coeffs Z₀.Y w ⟨i,k⟩,_,hw.diag,h,fun _ hj => hw.support hj,hw.eliminate⟩

theorem graph_pivots :
    ∃ e : Board E F → P.Internal, ∀ᶠ G in atTop, ∀ x, P.ValidPivots Z₀ x (e x) G := by
  choose e he using P.cell_pivots Z₀
  exact ⟨e,eventually_all.mpr he⟩

#print axioms graph_pivots

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
