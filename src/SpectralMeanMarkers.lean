import SpectralUniformFee

/-!
# Normalize the packet price with a uniform arbitrary error per copy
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

open Radicals.Active
variable {α : Type} [Fintype α] (W : α → ℝ) (h : α → R.shape.Leaf → ℝ)
    (ξ δ : ℝ)

open scoped BigOperators
variable (D H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

def meanWidth := (𝔼 a, W a) * P.inputMass

def history := (∑ i, P.leafContact R i) + (𝔼 a, ∑ i, P.historyFee R h 0 i a)

def principalPrice := P.meanWidth W + P.history R h +
  ∑ i, (P.bundle R D H N f frame).leaves i

theorem normalized [Nonempty α]
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E) :
    P.currentFee R (P.radii R W h δ) δ =
      Fintype.card α * (P.principalPrice R W h D H N f frame + P.penalty R δ) := by
  rw [P.current_price R W h δ δ D H N f frame hd,P.history_price]
  simp only [principalPrice,meanWidth,history,penalty,historyTotal,mul_add,
    ←mul_assoc,Fintype.card_mul_expect]
  ring

theorem average_history :
    (𝔼 a, ∑ i, P.historyFee R h 0 i a) =
      ∑ i, ∑ l, Radicals.Active.remainder (R.leaf (P.packet i) l) l (𝔼 a, h a l) 0 := by
  simp only [expect_sum_comm,historyFee,Radicals.Active.remainder,add_zero,
    div_eq_mul_inv,←mul_expect,←expect_mul]

#print axioms normalized

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
