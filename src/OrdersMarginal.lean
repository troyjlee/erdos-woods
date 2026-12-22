import OrdersPeel

/-! # Cancellation of complementary factors in predicted increments -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
open Real Finset NumberField
open scoped Classical BigOperators

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : Λ → Type}
    [∀ a, Fintype (R a)] {Y : Λ → Type} [∀ a, Fintype (Y a)]
    {K : Type} [Field K] [NumberField K]

variable [∀ a, Nonempty (R a)]
    {a b d d' : ∀ l, R l → ℝ} {D W : ℝ}

theorem zero_depth_mean (ha : ∀ l, ∑ j, a l j = 0) :
    𝔼 i, depth a i = 0 := by
  rw [depth_mean]
  simp only [Fintype.expect_eq_sum_div_card,ha,zero_div,sum_const_zero]

theorem complement_mean (ha : ∀ l, ∑ j, a l j = 0) (p : Λ) :
    𝔼 i : outside p R, depth (fun l : {l // l ≠ p} => a l) i = 0 :=
  zero_depth_mean (fun l => ha l)

theorem marginal_depth (ha : ∀ l, ∑ j, a l j = 0) (p : Λ) (d : R p → ℝ) (W : ℝ) :
    𝔼 i, d (i p) * profile W a i = 𝔼 j, d j * (W + a p j) := by
  refine (Fintype.expect_equiv (peel p R) (fun i =>
    d i.1 * profile W a (peel p R i)) _ (fun i => by rw [peel_here])).symm.trans ?_
  rw [←univ_product_univ,expect_product]
  refine expect_congr rfl fun j _ => ?_
  simp only [profile,depth_peel,←add_assoc,←Finset.mul_expect,expect_add_distrib,
    expect_const univ_nonempty,complement_mean ha p,add_zero]

theorem columns (ha : ∀ l, ∑ j, a l j = 0) (d : ∀ l, R l → ℝ) (W D : ℝ) :
    density (profile W a) (profile D d) = D * W + ∑ p, 𝔼 j, d p j * (W + a p j) := by
  unfold density
  simp only [show profile D d = fun i => D + ∑ p, d p (i p) from rfl,add_mul,
    sum_mul,expect_add_distrib,expect_sum_comm,←Finset.mul_expect,marginal_depth ha]
  simp only [profile,expect_add_distrib,expect_const univ_nonempty,zero_depth_mean ha,add_zero]

theorem switched (p : Λ) (ha : ∀ l, ∑ j, a l j = 0) (hb : ∀ l, ∑ j, b l j = 0)
    (he : ∀ l, l ≠ p → a l = b l) (hd : ∀ l, l ≠ p → d l = d' l)
    (hz : ∀ j, d p j = 0) :
    density (profile W b) (profile D d') - density (profile W a) (profile D d) =
      𝔼 j, d' p j * (W + b p j) := by
  rw [columns ha,columns hb,add_sub_add_left_eq_sub,←sum_sub_distrib,
    sum_eq_single_of_mem p (mem_univ _)]
  · simp [hz]
  · intro l _ hl
    rw [he l hl,hd l hl,sub_self]

#print axioms switched
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
