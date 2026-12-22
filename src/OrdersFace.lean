import OrdersMarginal

/-! # Local data for the selected matrix switch -/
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

def multiplicity (A : Pattern K s k ι) (symbol : α → Fin (k+1)) (z : ι)
    (l : Gal(K/ℚ)) (i : α) := (markedLeaves A (symbol i) l z).card

def mass (M : Mesh ι) (credit : ι → Gal(K/ℚ) → α → ℕ) (i : α) :=
  ∑ z, ∑ l, (M.band z).len * credit z l i

def column (M : Mesh ι) (A : Pattern K s k ι) (symbol : α → Fin (k+1)) (penalty : α → ℝ) (i : α) :=
  mass M (multiplicity A symbol) i / finrank ℚ K - penalty i

/-- A single admissible square test. The same upper bounds on its depths
  and logarithmic residuals are used for all candidates. -/
structure Face (M : Mesh ι) (A : Pattern K s k ι) (P : Nat.Primes)
    (symbol : α → Fin (k+1)) (penalty : α → ℝ) (H B : ℝ) where
  op : Matrix α α (𝓞 K)
  reversible : ∃ N, N * op = 1
  pred : α → Finset α
  prior : ∃ idx : α → ℕ, ∀ i j, j ∈ pred i → idx j < idx i
  credit : ι → Gal(K/ℚ) → α → ℕ
  matched : ∀ z l, ∃ f : α ≃ α, ∀ i, credit z l i = multiplicity A symbol z l (f i)
  pivots : ∀ z l, Tensor.Witness P op pred (multiplicity A symbol z l) (credit z l)
  logs : α → Sweep.Emb K → ℝ
  predicts : Predicted op pred (column M A symbol penalty) logs
  volume : ∀ σ, ∑ i, logs i σ = ∑ i, column M A symbol penalty i
  bounded : ∀ i σ, |logs i σ| ≤ B
  depth : α → ℝ
  valid : ∀ i, 0 ≤ depth i ∧ depth i ≤ H
  ordered : ∀ i j, j ∈ pred i → depth i ≤ depth j

namespace Face
variable (F : Face M A P symbol penalty H B)

def profit (i : α) := (∑ σ, F.logs i σ) - mass M F.credit i

theorem balanced : ∑ i, F.profit i = -∑ i, (finrank ℚ K:ℝ) * penalty i := by
  simp only [profit,sum_sub_distrib]
  rw [sum_comm]
  simp only [F.volume,column,sum_const,card_univ,nsmul_eq_mul]
  have he : (0:ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [show Fintype.card (Sweep.Emb K) = finrank ℚ K from NumberField.Embeddings.card K ℂ,
    sum_sub_distrib,←sum_div,mul_sub,mul_div_cancel₀ _ he.ne',←Finset.mul_sum]
  suffices hmass : ∑ i, mass M (multiplicity A symbol) i = ∑ i, mass M F.credit i by
    rw [hmass]
    ring
  simp only [mass]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  obtain ⟨f,hf⟩ := F.matched z l
  simp only [hf]
  exact (f.sum_comp (fun i => (M.band z).len * multiplicity A symbol z l i)).symm

#print axioms balanced
end Face
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
