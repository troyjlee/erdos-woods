import OrdersTensorRows

/-! # Product averages and a centered exponential bound -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor

open Real Finset
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ l, Fintype (R l)] [∀ l, Nonempty (R l)] {Y : Type} [Fintype Y] [Nonempty Y]
variable {d : ∀ l, R l → ℝ} {f : Y → ℝ} {a b t H : ℝ}

omit [∀ l, Nonempty (R l)] in
theorem product_average (g : ∀ l, R l → ℝ) :
    𝔼 x : ∀ l, R l, ∏ l, g l (x l) = ∏ l, 𝔼 i, g l i := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_pi,Nat.cast_prod,
    Finset.prod_div_distrib]
  rw [Fintype.prod_sum]

theorem marginal (a : Λ) (g : R a → ℝ) :
    𝔼 x : ∀ l, R l, g (x a) = 𝔼 i, g i := by
  let h (l : Λ) (i : R l) := if h : l = a then g (h ▸ i) else 1
  have hp (x : ∀ l, R l) : ∏ l, h l (x l) = g (x a) := by
    rw [prod_eq_single_of_mem a (mem_univ _)]
    · simp [h]
    · intro b _ hb
      simp [h,hb]
  rw [←show (fun x : ∀ l, R l => ∏ l, h l (x l)) = fun x => g (x a) from funext hp,
    product_average]
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · simp [h]
  · intro b _ hb
    simp [h,hb,expect_const univ_nonempty]

theorem depth_mean (d : ∀ l, R l → ℝ) :
    𝔼 x, depth d x = ∑ l, 𝔼 i, d l i := by
  simp only [depth,expect_sum_comm,marginal]

theorem exp_mean {f : Y → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ H) (ht : |t| * H ≤ 1) :
    𝔼 i, exp (t*(f i - 𝔼 j, f j)) ≤ exp ((t*H)^2) := by
  have hlo := Finset.expect_nonneg (s:=univ) (fun i _ => (hf i).1)
  have hhi := Finset.expect_le (f:=f) univ_nonempty fun i _ => (hf i).2
  have hb i : |t*(f i - 𝔼 j, f j)| ≤ |t| * H := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
    · linarith only [hhi,(hf i).1]
    · linarith only [hlo,(hf i).2]
  apply le_trans _ (Real.add_one_le_exp _)
  calc
    _ ≤ 𝔼 i, ((t*H)^2 + 1 + t*(f i - 𝔼 j, f j)) := by
      apply expect_le_expect
      intro i _
      have hx := abs_le.mp (Real.abs_exp_sub_one_sub_id_le ((hb i).trans ht))
      have hy := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
      rw [sq_abs,mul_pow (|t|), sq_abs,←mul_pow] at hy
      linarith only [hx.2,hy]
    _ = _ := by
      rw [expect_add_distrib,expect_const univ_nonempty,←Finset.mul_expect,
        expect_sub_distrib,expect_const univ_nonempty,sub_self,mul_zero,add_zero]

#print axioms depth_mean
#print axioms exp_mean
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
