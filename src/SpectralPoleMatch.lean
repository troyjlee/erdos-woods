import SpectralScalarSheet
import SpectralPacketSupply
import SpectralPole
import OrdersRouting

/-!
# Match every pole in a panel to its integral flag and order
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

variable {u : ℝ} (hu : 0 ≤ u)
open Cone WindowPrice

def sheets (i : Index P.plan.process.grade) : Sheet E F.Label :=
  Option.elim (Index.forget _ i) (r.sheet F (V.trace F) (2*m) hu) P.scalarSheet

theorem sheets_active (hm : 0 < m) (T : Finset (FinPlace E))
    (h : (r.sheet F (V.trace F) (2*m) hu).Useful T) :
    Discount.Active P.Dimensions (P.sheets hu) T := by
  intro i
  change Option P.plan.Out at i
  cases i with
  | none =>
    change if 2*m = 0 then _ else _
    rw [ite_eq_right (show 2*m ≠ 0 by omega)]
    exact h
  | some i =>
    exact P.scalar_plain i T

theorem match_poles (i : Index P.plan.process.grade) (w : Pole E (Rows (P.Dimensions i)))
    (hw : w ∈ (P.sheets hu i).poles r (P.Dimensions i)) :
    ∃ (x : Board E F) (k : Rows (P.Dimensions i)), w.label = x.1⁻¹ ∧ w.band = x.2.val ∧
      w.order = P.vector x ⟨i,k⟩ ∧ w.row = rho (P.Dimensions i) (P.stencils x i) k := by
  obtain ⟨τ,⟨b,I⟩,k,he,rfl⟩ := hw
  refine ⟨(τ⁻¹,I),k,(inv_inv τ).symm,?_,?_⟩
  · change Option P.plan.Out at i
    cases i <;> rfl
  change Option P.plan.Out at i
  cases i with
  | none =>
    change r.col τ = b at he
    subst b
    have h : r.cellLabel F τ⁻¹ I = (r.col τ,I) := by simp [cellLabel,col_inverse]
    constructor
    · exact ((P.main_order (τ⁻¹,I) k).trans (by simp only [h];rfl)).symm
    · change rho (2*m) (Relative.constants (r.sheetRows F (r.col τ,I)) τ.symm) k =
        rho (2*m) (Relative.constants (r.sheetRows F (r.cellLabel F τ⁻¹ I)) τ⁻¹) k
      rw [h]
      rfl
  | some l =>
    change r.shade τ = b at he
    subst b
    refine ⟨?_,rfl⟩
    change P.handOrders l (r.shade τ) I + k.val * 0 = P.plan.output (τ⁻¹,I) l
    rw [mul_zero,add_zero,← r.shade_inverse τ,P.from_hand]

#print axioms match_poles

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
