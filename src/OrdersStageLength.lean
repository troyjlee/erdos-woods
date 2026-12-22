import OrdersStageGrowth

/-! # Separating the predictable columns from the common logarithmic length -/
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

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions M A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face M A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q M A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

def excess (n : ℕ) (s : Shape) (k : ℕ) (δ : ℝ) :=
  n * (Fintype.card s.Leaf * ((k:ℝ)*δ))

def offset (n h : ℕ) (w τ : ℝ) :=
  w + τ + (active n h).card * (V.totalWidth / finrank ℚ K)

omit [DecidableEq α] [Fintype α] in
theorem column_rate (i : Fin n → α) :
    Tensor.depth (wgt (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) h) i =
      (∑ a ∈ active n h, mass M (multiplicity A symbol) (i a) / finrank ℚ K) -
        ∑ a, penalty (i a) := by
  rw [Tensor.depth,active,sum_filter,←sum_sub_distrib]
  exact sum_congr rfl fun a _ => by by_cases h' : a.val < h <;> simp [wgt,h',column]

omit [DecidableEq α] [Fintype α] in
theorem combined_rate [IsGalois ℚ K] (hd : 0 ≤ δ) (i : Fin n → α) (pick : Fin n → Fin c) :
    width penalty w i + (∑ j, log (factor (V.path β (timeline symbol pick h i)) j)) ≤
      Tensor.depth (wgt (M:=M) (A:=A) (symbol:=symbol) (penalty:=penalty) h) i +
        offset V n h w (excess n s k δ) := by
  rw [column_rate,width,offset]
  simp only [path_product]
  have hh := sum_le_sum (s:=active n h) fun a _ => one_bound (symbol:=symbol) V hd (i a)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have hk := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_univ (active n h)).trans (Fintype.card_fin n).le))
    (by positivity : 0 ≤ Fintype.card s.Leaf * ((k:ℝ)*δ))
  rw [sum_comm (s:=univ) (t:=active n h)]
  unfold excess
  linarith only [hh,hk]

theorem fee_exact (r w : ℝ) (ℓ : ℕ) (i : Fin n → α) :
    V.fee (active n h) D.credit (D.logs h) (offset V n h w r) ℓ i =
      D.rate h w ℓ i + finrank ℚ K * (r+10) := by
  rw [D.fee h V _ w,offset]
  have hn : (0:ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  field_simp
  ring

#print axioms combined_rate
#print axioms fee_exact
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
