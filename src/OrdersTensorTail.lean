import OrdersTensorMean

/-! # Controlling the total change in depths outside a central interval -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor

open Real Finset
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ l, Fintype (R l)] [∀ l, Nonempty (R l)] {Y : Type} [Fintype Y] [Nonempty Y]
variable {d : ∀ l, R l → ℝ} {f : Y → ℝ} {a b t H : ℝ}

theorem exp_depth
    (hd : ∀ l i, 0 ≤ d l i ∧ d l i ≤ H)
    (ht : |t| * H ≤ 1) :
    𝔼 x, exp (t*(depth d x - 𝔼 y, depth d y)) ≤
      exp (Fintype.card Λ * (t*H)^2) := by
  have e (x : ∀ l, R l) : exp (t*(depth d x - 𝔼 y, depth d y)) =
      ∏ l, exp (t * (d l (x l) - 𝔼 j, d l j)) := by
    rw [depth_mean,depth,←sum_sub_distrib,Finset.mul_sum,exp_sum]
  simp only [e]
  rw [product_average (fun l i => exp (t * (d l i - 𝔼 j, d l j)))]
  have he : (∏ _l : Λ, exp ((t*H)^2)) = exp (Fintype.card Λ * (t*H)^2) := by
    rw [prod_const,card_univ,exp_nat_mul]
  exact le_trans (prod_le_prod₀ (fun l _ => expect_nonneg fun i _ => (exp_pos _).le)
    (fun l _ => exp_mean (hd l) ht)) he.le

omit [Nonempty Y] in
theorem tail_average {f : Y → ℝ} (ht : 0 < t) (h : 𝔼 i, exp (t*f i) ≤ exp b) (a : ℝ) :
    𝔼 i, max 0 (f i - a) ≤ exp (b-t*a) / t := by
  rw [le_div_iff₀ ht,expect_mul,exp_sub,le_div_iff₀ (exp_pos _),expect_mul]
  apply le_trans _ h
  apply expect_le_expect
  intro i _
  rw [←le_div_iff₀ (exp_pos _),←exp_sub,←mul_sub,mul_comm]
  rcases le_total 0 (f i-a) with he|he
  · rw [max_eq_right he]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · rw [max_eq_left he,mul_zero]
    exact (exp_pos _).le

def smallTail (n : ℕ) (H t a : ℝ) := exp (n*(t*H)^2 - t*a) / t

theorem tails
    (hd : ∀ l i, 0 ≤ d l i ∧ d l i ≤ H) (ht : 0 < t) (hs : t * H ≤ 1) (a : ℝ) :
    let μ := 𝔼 x, depth d x
    let δ := smallTail (Fintype.card Λ) H t a
    (𝔼 i, max 0 (depth d i - μ - a)) ≤ δ ∧
    (𝔼 i, max 0 (μ - depth d i - a)) ≤ δ := by
  refine ⟨tail_average (f:=fun i => depth d i - 𝔼 x, depth d x) ht
    (exp_depth hd (by simpa only [abs_of_pos ht] using hs)) a,
    tail_average (f:=fun i => (𝔼 x, depth d x) - depth d i) ht ?_ a⟩
  have h := exp_depth (t:=-t) hd (by rwa [abs_neg,abs_of_pos ht])
  rw [neg_mul t H,neg_sq] at h
  simpa only [neg_mul,←mul_neg,neg_sub] using h

#print axioms tails
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
