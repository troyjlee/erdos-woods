import OrdersFaceIdentity
import SpectralSelectionPattern
import SpectralFullScale
import SpectralDirectFace

/-!
# The actual symbol widths and pivot deductions equal the graph weights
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
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

open Tree.Tiling Tree.Tiling.Palette

omit [IsGalois ℚ E] in
theorem mesh_weight (f : Board E F → ℕ) :
    (∑ I, ∑ g : Gal(E/ℚ), (F.mesh.band I).len * f (g⁻¹,I)) =
    ∑ x, lengths x * f x := by
  rw [sum_comm,Fintype.sum_prod_type]
  exact Equiv.sum_comp (Equiv.inv (Gal(E/ℚ))) (fun g : Gal(E/ℚ) =>
    ∑ I : F.Piece, I.val.len * f (g,I))

theorem actual_weight (i : P.Full) :
    Palette.mass F.mesh (Palette.multiplicity (P.scheme R) P.letter) i =
      ∑ x, lengths x * P.fullOrder x i := by
  simp only [Palette.mass,P.marked]
  exact mesh_weight (fun x => P.fullOrder x i)

theorem actual_column :
    Palette.column F.mesh (P.scheme R) P.letter 0 = fun i => log (P.fullScale i) := by
  funext i
  rw [Palette.column,P.actual_weight R]
  rcases i with (i|i)|i
  · simp only [fullScale,Metric.scales,Metric.balance,Sum.elim_inl,Real.log_exp,
      packetLog,boardLength,Layout.logarithmic,←Nat.card_eq_fintype_card (α:=Gal(E/ℚ)),
      IsGalois.card_aut_eq_finrank,Pi.zero_apply,sub_zero,Fintype.sum_prod_type]
    simp [lengths,fullOrder,Lift.padding,loadAt,padded,mul_comm]
  · simp [lengths,fullOrder,Lift.padding,loadAt,padded,fullScale,Metric.scales,Metric.balance]
  · simp [lengths,fullOrder,Lift.padding,fullScale,Metric.scales]

include R in
theorem scale_one (i : P.Full) : 1 ≤ P.fullScale i := by
  rw [←log_nonneg_iff (P.fullScale_pos i),←show
    Palette.column F.mesh (P.scheme R) P.letter 0 i = log (P.fullScale i) from
      congrFun (P.actual_column R) i]
  rw [Palette.column,Pi.zero_apply,sub_zero]
  exact div_nonneg (Palette.mass_nonneg _ _) (Nat.cast_nonneg _)

def permutations (e : Board E F → P.Internal) (I : F.Piece) (g : Gal(E/ℚ)) :=
  P.reassign (g⁻¹,I) (e (g⁻¹,I))

theorem charged_weights (e : Board E F → P.Internal) :
    Palette.mass F.mesh (Metric.Direct.counts (P.permutations e) (P.scheme R) P.letter) =
    P.expenses e := by
  funext i
  simp only [Palette.mass,Metric.Direct.counts,P.marked,permutations,expenses,Metric.load]
  exact mesh_weight (fun x => P.fullOrder x (P.reassign x (e x) i))

#print axioms actual_column
#print axioms charged_weights

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
