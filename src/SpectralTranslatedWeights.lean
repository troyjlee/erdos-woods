import SpectralRotated

/-!
# The packet scale and reassigned masses are translation invariant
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

variable (σ : Gal(E/ℚ)) (D : ℝ)


omit [IsGalois ℚ E] in
theorem translated_weight (f : Board E F → ℕ) :
    (∑ I, ∑ g : Gal(E/ℚ), (F.mesh.band I).len * f (g⁻¹ * σ,I)) =
    ∑ x, lengths x * f x := by
  rw [sum_comm,Fintype.sum_prod_type]
  exact Equiv.sum_comp ((Equiv.inv (Gal(E/ℚ))).trans (Equiv.mulRight σ))
    (fun g : Gal(E/ℚ) => ∑ I : F.Piece, I.val.len * f (g,I))

theorem translated_column :
    Palette.column F.mesh (P.rotated R) (P.translated ∘ P.mainLetter σ)
      (P.reserveFee D ∘ P.mainLetter σ) = fun i => log (P.fullScale i) := by
  rw [← P.actual_column R]
  funext i
  rw [Palette.column,Palette.column,P.actual_weight R]
  simp only [Palette.mass,P.rotated_order]
  rw [translated_weight σ (fun x => P.fullOrder x i)]
  rfl

def translatedPerm (e : Board E F → P.Internal) (I : F.Piece) (g : Gal(E/ℚ)) :=
  P.reassign (g⁻¹*σ,I) (e (g⁻¹*σ,I))

theorem translated_charges (e : Board E F → P.Internal) :
    Palette.mass F.mesh (Metric.Direct.counts (P.translatedPerm σ e)
      (P.rotated R) (P.translated ∘ P.mainLetter σ)) = P.expenses e := by
  funext i
  simp only [Palette.mass,Metric.Direct.counts,P.rotated_order,translatedPerm,expenses,Metric.load]
  exact translated_weight σ (fun x => P.fullOrder x (P.reassign x (e x) i))

#print axioms translated_column
#print axioms translated_charges

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
