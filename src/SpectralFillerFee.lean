import SpectralFillerOrders

/-!
# The cost of the extra fillers cancels their increase of the offset
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
open Schedule OAI.NumberTheory.Transcendence.Arith Sweep.Bands
variable {q : ℕ} {δ : ℝ}
    (D : Instructions M A P symbol penalty H B n c) (p : Fin n) (b : Fin c)
    {R : Type} [Fintype R] (r : R → α)
variable (V : Palette q M A δ) {U g : ℝ} (Z : V.Display n c U g) (hmesh : V.Clear U)

omit [Fintype R] in
theorem credit_filled (o : slices p α × R) :
    (Z.folded hmesh).Credit (fun z l => D.auxiliaryTarget p b r V z l o) =
    (Z.folded hmesh).Credit (fun z l => D.auxDemand p (V:=V) (Equiv.refl _) r z l o) +
      V.totalWidth := by
  unfold auxiliaryTarget auxDemand
  rw [fixed_credit,fixed_credit,more_active,sum_insert (by simp)]
  simp only [weight,ite_true,Nat.cast_zero,mul_zero,sum_const_zero,zero_add]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have h : a ≠ p := ne_of_lt (mem_active.mp ha)
  simp only [h,ite_false]
  rfl

theorem offset_next (w v : ℝ) :
    offset V n (p.val+1) w v = offset V n p.val w v + V.totalWidth / finrank ℚ K := by
  rw [offset,offset,more_active,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]
  ring

omit [Fintype R] in
theorem unit_filled (w v : ℝ) (ℓ : ℕ) (o : slices p α × R) :
    (Z.folded hmesh).unitCost (D.auxiliaryTarget p b r V) (D.auxLogs p (Equiv.refl _) r) ℓ
      (offset V n (p.val+1) w v) o =
    (Z.folded hmesh).unitCost (D.auxDemand p (V:=V) (Equiv.refl _) r)
      (D.auxLogs p (Equiv.refl _) r) ℓ (offset V n p.val w v) o := by
  have he : (finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [unitCost,unitCost,credit_filled,offset_next]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Sweep.Emb K) = finrank ℚ K from NumberField.Embeddings.card K ℂ]
  field_simp
  ring

theorem fee_filled [Nonempty α] (w v : ℝ) (ℓ : ℕ) (hf : ∀ i, penalty (r i) = 0) :
    ∑ o, (Z.folded hmesh).unitCost (D.auxiliaryTarget p b r V) (D.auxLogs p (Equiv.refl _) r) ℓ
      (offset V n (p.val+1) w v) o = Fintype.card (slices p α) *
        (Fintype.card R * residual K penalty n w ℓ + Fintype.card R * (finrank ℚ K * (v+10))) := by
  simp only [unit_filled]
  exact D.aux_unitCost p Z hmesh (Equiv.refl _) r w v ℓ hf

#print axioms fee_filled

end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
