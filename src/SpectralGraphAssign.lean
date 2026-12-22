import SpectralStencilRank
import SpectralNeutralProduct
import SpectralPacketSupply

/-!
# Send all positive graph orders to output rows while preserving the block sums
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

abbrev Full := P.Packets ⊕ P.ColumnsOf

def fullOrder (x : Board E F) : P.Full → ℕ := padding (P.loadAt x) P.Dimensions

def flip (x : Board E F) : P.Full → P.Full
  | .inl (.inl i) => .inr (P.assign x i)
  | .inl (.inr i) => .inl (.inr i)
  | .inr l => .inl (.inl ((P.assign x).symm l))

theorem flip_twice (x : Board E F) (i : P.Full) :
    P.flip x (P.flip x i) = i := by
  rcases i with (i|i)|l <;> simp [flip]

def exchange (x : Board E F) : Equiv.Perm P.Full :=
  ⟨P.flip x,P.flip x,P.flip_twice x,P.flip_twice x⟩

abbrev Internal := ∀ j, Equiv.Perm (Rows (P.Dimensions j))

def reassign (x : Board E F) (e : P.Internal) : Equiv.Perm P.Full :=
  (Equiv.sumCongr (Equiv.refl P.Packets) (Equiv.sigmaCongrRight e)).trans (P.exchange x)

theorem reassign_packet (x : Board E F) (e : P.Internal) (l : P.Packets) :
    P.fullOrder x (P.reassign x e (.inl l)) = 0 := by
  rcases l with i|l <;> rfl

theorem reassign_column (x : Board E F) (e : P.Internal) (i) (k : Rows (P.Dimensions i)) :
    P.fullOrder x (P.reassign x e (.inr ⟨i,k⟩)) = P.vector x ⟨i,e i k⟩ :=
  P.assign_order x ⟨i,e i k⟩

theorem reassign_total (x : Board E F) (e : P.Internal) (i) :
    (∑ k : Rows (P.Dimensions i), P.fullOrder x (P.reassign x e (.inr ⟨i,k⟩))) =
      P.blockOrders i x := by
  simp_rw [P.reassign_column]
  exact Equiv.sum_comp (e i) (fun k => P.vector x ⟨i,k⟩)

#print axioms reassign_total

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
