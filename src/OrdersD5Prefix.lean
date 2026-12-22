import OrdersD5Quotient

/-! # Prefix variation in the presence of arbitrary transformed taps -/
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



theorem quotient_bound (hd : ∀ i, d i ≤ T.prefixDepth) :
    (B.shifted T L W (ℓ*ξ)).UB ((B.assayAt T ℓ W d).read L)
      (Asymptotic.const L.U (I.mass * Fintype.card m * finrank ℚ K * log ξ *
        ∑ i, (T.prefixDepth-d i))) := by
  have hz := B.shifted_le T L W d ℓ
  have hr : voices L.series B.env W B.waves d ≤ (B.assayAt T ℓ W d).read L := by
    rw [assayAt,Test.read_add,bill_read]
    exact le_sup_right
  let v (i : R) := I.mass * (T.prefixDepth-d i) * (finrank ℚ K * log ξ)
  have he : I.mass * Fintype.card m * finrank ℚ K * log ξ *
      ∑ i, (T.prefixDepth-d i) = ∑ i, ∑ _ : m, v i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by simp only [v,sum_const,card_univ,nsmul_eq_mul]; ring
  rw [he,map_sum]
  let Q i k := see L.series B.env (d i) (form W (B.waves k) i) ⊔
    see L.series B.env T.prefixDepth (modO ℓ ∘ form W (B.waves k) i)
  refine (Read.ub_finset_sup (S:=fun i => univ.sup (Q i)) ?_).mono le_rfl ?_
  · intro i _
    rw [map_sum]
    exact Read.ub_finset_sup fun k _ => quotient_price L ℓ ξ
      (form_typed (B.typed k)) (hd i)
  · refine Finset.sup_le fun i hi => Finset.sup_le fun k hk => sup_le ?_ ?_
    · exact le_trans (Finset.le_sup (f:=fun k => see L.series B.env (d i)
        (form W (B.waves k) i)) hk) (le_trans (Finset.le_sup (f:=fun i =>
          univ.sup fun k => see L.series B.env (d i) (form W (B.waves k) i)) hi) hr)
    · exact le_trans (Finset.le_sup (f:=fun k => see L.series B.env T.prefixDepth
        (modO ℓ ∘ form W (B.waves k) i)) hk) (le_trans (Finset.le_sup (f:=fun i =>
          univ.sup fun k => see L.series B.env T.prefixDepth
            (modO ℓ ∘ form W (B.waves k) i)) hi) hz)

#print axioms quotient_bound
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
