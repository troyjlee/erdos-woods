import OrdersD5Prefix

/-! # Price of a common prefix extension with arbitrary taps -/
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
  (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (P : System K)

variable {κ : ℝ} {v : FinPlace K} (L : ScaledModel v κ)
    (W : Matrix R Ω (𝓞 K)) (d : R → ℝ) (ℓ ξ : ℕ)
    [NeZero ℓ] [NeZero ξ]


theorem prefix_extension [DecidableEq Ω] [Profiles] {W' : Matrix Ω R (𝓞 K)}
    (hw : W' * W = 1) (hd : ∀ i, d i ≤ T.prefixDepth) :
    P.C.cost (B.assayAt T (ℓ*ξ) W d) ≤
      P.C.cost (B.assayAt T ℓ W d) +
      I.mass * Fintype.card m * finrank ℚ K * log ξ * ∑ i, (T.prefixDepth-d i) := by
  transfer_price P.C_transfer
  intro L
  rw [←Asymptotic.const_le (u:=L.U),map_add,L.const_testPrice,L.const_testPrice]
  exact ((B.quotient_bound T L W d ℓ ξ hd).sup_left ((B.assayAt T ℓ W d).read L)
    |>.mono (B.shifted_recover T L W d (ℓ*ξ) ℓ hw) (by simp only [sup_idem]; exact le_rfl)).cost

#print axioms prefix_extension
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
