import OrdersFace

/-! # The passive factor and the identity matrix with markers -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {M : Mesh ι} {A : Pattern K s k ι}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

omit [DecidableEq α] [Fintype α] in
theorem mass_nonneg (credit : ι → Gal(K/ℚ) → α → ℕ) (i : α) :
    0 ≤ mass M credit i :=
  sum_nonneg fun z _ => sum_nonneg fun _ _ =>
    mul_nonneg (M.band z).len_pos.le (Nat.cast_nonneg _)

omit [NumberField K] in
theorem predict_one (w : α → ℝ) :
    Predicted (1 : Matrix α α (𝓞 K)) (fun _ => ∅) w (fun i _ => w i) := by
  refine fun i σ => ⟨fun _ => 0,fun _ _ => rfl,?_⟩
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [two_mul,exp_add,sq]
  · intro j _ hj
    simp [Matrix.one_apply,Ne.symm hj]

omit [NumberField K] in
theorem witness_one (P : Nat.Primes) (a : α → ℕ) :
    Tensor.Witness P (1 : Matrix α α (𝓞 K)) (fun _ => ∅) a a := by
  refine fun i _ => ⟨0,1,one_ne_zero,?_,fun _ _ => rfl,?_⟩
  · simpa only [map_one,Int.cast_one,abs_one] using
      (show (1:ℝ) < P.val by exact_mod_cast P.property.one_lt)
  · intro j hj
    have hij : i ≠ j := fun h => (h ▸ hj : a j < a j).false
    simp [Matrix.one_apply,hij]

namespace Face

def identity (hB : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H) :
    Face M A P symbol penalty H B where
  op := 1
  reversible := ⟨1,one_mul _⟩
  pred := fun _ => ∅
  prior := ⟨fun _ => 0,fun _ _ h => by simp at h⟩
  credit := multiplicity A symbol
  matched := fun z l => ⟨Equiv.refl _,fun _ => rfl⟩
  pivots := fun z l => witness_one P _
  logs := fun i _ => column M A symbol penalty i
  predicts := predict_one _
  volume := fun _ => rfl
  bounded := fun i _ => hB i
  depth := fun _ => 0
  valid := fun _ => ⟨le_rfl,hH⟩
  ordered := fun _ _ _ => le_rfl

@[simp] theorem identity_profit (hB : ∀ i, |column M A symbol penalty i| ≤ B) (hH : 0 ≤ H) :
    (identity (P:=P) hB hH).profit = fun i => -(finrank ℚ K * penalty i) := by
  funext i
  have hn : (0:ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  simp only [profit,identity,column,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Sweep.Emb K) = finrank ℚ K from NumberField.Embeddings.card K ℂ,
    mul_sub,mul_div_cancel₀ _ hn.ne']
  ring

variable (F : Face M A P symbol penalty H B)
theorem credit_le (z l i) : F.credit z l i ≤ Fintype.card s.Leaf := by
  obtain ⟨f,h⟩ := F.matched z l
  rw [h]
  exact card_le_univ _

theorem profit_le (i : α) : F.profit i ≤ finrank ℚ K * B := by
  apply (sub_le_self _ (mass_nonneg _ _)).trans
  refine (sum_le_sum fun σ _ => (abs_le.mp (F.bounded i σ)).2).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Sweep.Emb K) = finrank ℚ K from NumberField.Embeddings.card K ℂ]

#print axioms identity_profit
end Face
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
