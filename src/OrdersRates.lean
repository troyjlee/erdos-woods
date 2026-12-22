import OrdersAdvance

/-! # The predictor total and its uniform bounds -/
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

def width (penalty : α → ℝ) (w : ℝ) (i : Fin n → α) :=
  w - ∑ a, penalty (i a)

def reference (K : Type) [Field K] [NumberField K] (penalty : α → ℝ)
    (w : ℝ) (ℓ : ℕ) (i : Fin n → α) :=
  finrank ℚ K * (width penalty w i - log ℓ)

theorem fee {q : ℕ} {δ : ℝ} (V : Palette q M A δ) (r w : ℝ) (ℓ : ℕ) (i : Fin n → α) :
    V.fee (active n h) D.credit (D.logs h) r ℓ i =
      D.rate h w ℓ i +
        (finrank ℚ K * (r + 10 - w) - (active n h).card * V.totalWidth) := by
  rw [fee_oracle (w:=w),oracle,D.predicted]
  rfl

theorem residual_floor (hp : ∀ j, penalty j ≤ B) (i : Fin n → α) (σ) :
    -(n * B) ≤ ∑ a, D.logs h a (i a) σ := by
  calc
    _ = ∑ _a : Fin n, -B := by simp
    _ ≤ _ := sum_le_sum fun a _ => by
      rw [logs]
      split
      · exact (abs_le.mp ((D.face a).bounded _ _)).1
      · exact neg_le_neg (hp _)

theorem rate_le (hB : 0 ≤ B) (hp : ∀ j, 0 ≤ penalty j) (hn : 1 ≤ ℓ)
    (i : Fin n → α) : D.rate h w ℓ i ≤ finrank ℚ K * (w + n * B) := by
  have hh a : D.gain h a (i a) ≤ finrank ℚ K * B := by
    rw [gain]
    split
    · exact (D.face a).profit_le _
    · exact le_trans (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (hp _))) (by positivity)
  have h₁ := sum_le_sum (s:=univ) (fun a _ => hh a)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  rw [rate,Tensor.profile,Tensor.depth]
  linarith only [h₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (finrank ℚ K))
    (log_nonneg (show (1:ℝ) ≤ ℓ by exact_mod_cast hn))]

variable [Nonempty α]

theorem rate_mean (w : ℝ) (ℓ : ℕ) :
    𝔼 i, D.rate h w ℓ i =
      finrank ℚ K * (w-log ℓ) - n * (finrank ℚ K * 𝔼 i, penalty i) := by
  simp only [rate,Tensor.profile,expect_add_distrib,expect_const univ_nonempty,
    Tensor.depth_mean,D.average,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem rate_balance (w : ℝ) (ℓ : ℕ) :
    ∑ i, D.rate h w ℓ i =
      ∑ i : Fin n → α, reference K penalty w ℓ i := by
  apply (div_left_inj' (show (Fintype.card (Fin n → α):ℝ) ≠ 0 from
    by exact_mod_cast Fintype.card_ne_zero)).mp
  rw [←Fintype.expect_eq_sum_div_card,←Fintype.expect_eq_sum_div_card,D.rate_mean]
  simp only [reference,width,←Finset.mul_expect,expect_sub_distrib,expect_const univ_nonempty,
    expect_sum_comm,Tensor.marginal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms rate_balance
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
