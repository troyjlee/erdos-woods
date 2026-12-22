import SpectralPacketBatch

/-! # Unobserved endpoint of a block at a fixed prefix -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.PacketBatch
open NumberField Module Finset OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Schedule Sweep Sweep.Bands Implementation
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {η ε : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m]
  {χ Ω R : Type} [Fintype Ω] [Fintype R]
  (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (P : System K) [Profiles]

theorem fixed_price (ht : T.markerDepth ≤ T.backgroundDepth) :
    P.C.cost (B.fixed T) = P.C.cost (B.background T.backgroundDepth) := by
  apply le_antisymm <;> transfer_price P.C_transfer <;> intro L <;>
    rw [←Asymptotic.const_le (u:=L.U),L.const_testPrice,L.const_testPrice] <;>
    simp only [fixed,background,Test.read_add] <;>
    rw [sup_eq_left.mpr (base_mono (L:=L) B.impl _ _ ht)]

theorem initial_price (ℓ : ℕ) (W : Matrix R Ω (𝓞 K))
    (ht : T.markerDepth ≤ T.backgroundDepth) :
    B.press T ℓ P W (fun _ => 0) =
      P.C.cost (B.prior T ℓ) - P.C.cost (B.fixed T) - B.capacity T := by
  rw [B.press_eq T ℓ P W _ ht,B.fixed_price T P ht]
  suffices P.C.cost (B.assayAt T ℓ W (fun _ => 0)) = P.C.cost (B.prior T ℓ) by rw [this]
  have hzero {κ : ℝ} {v : FinPlace K} (L : ScaledModel v κ) :
      voices L.series B.env W B.waves (fun _ => 0) ≤ ⊥ := by
    refine Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => ?_
    rw [see,up_zero]
    exact Read.le_iff.mpr fun _ _ hw => World.sees_tap.mpr ⟨hw.assigns, hw.assigns.zero.map _⟩
  apply le_antisymm <;> transfer_price P.C_transfer <;> intro L <;>
    rw [←Asymptotic.const_le (u:=L.U),L.const_testPrice,L.const_testPrice,
      assayAt,Test.read_add,bill_read,le_bot_iff.mp (hzero L),sup_bot_eq]

#print axioms initial_price
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
