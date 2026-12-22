import SpectralPacketFormula

/-!
# The joint marker fee before averaging over prefix levels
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

def historyTotal := ∑ a, ∑ i, P.historyFee R h ξ i a

def slack := (Fintype.card P.Packets:ℝ) * tolerance R δ

variable (D H N : ℕ) (f : ℕ → ℝ) (frame : ℝ)

omit [Fintype α] in
theorem level_price
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E)
    (a : α) :
    (∑ i : P.Packets, totalFee (P.allocation R i) (P.radii R W h ξ a i) δ) =
      W a * P.inputMass + (∑ i, (P.bundle R D H N f frame).leaves i) +
      (∑ i, P.leafContact R i) + (∑ i, P.historyFee R h ξ i a) + P.slack R δ := by
  rw [Fintype.sum_sum_type]
  simp only [P.packet_price R W h ξ δ D H N f frame hd,P.empty_price,
    sum_add_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,slack,
    Packets,Metric.Augment,Fintype.card_sum,Nat.cast_add]
  unfold inputMass packetMass
  ring

theorem current_price
    (hd : localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E) :
    P.currentFee R (P.radii R W h ξ) δ =
      (∑ a, W a) * P.inputMass +
      Fintype.card α * ((∑ i, (P.bundle R D H N f frame).leaves i) +
        (∑ i, P.leafContact R i) + P.slack R δ) +
      P.historyTotal R h ξ := by
  simp only [currentFee,P.level_price R W h ξ δ D H N f frame hd,
    sum_add_distrib,←sum_mul,sum_const,card_univ,nsmul_eq_mul,historyTotal]
  ring

#print axioms current_price

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
