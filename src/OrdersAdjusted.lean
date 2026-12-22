import OrdersInstructions

/-! # Reserve-adjusted density increment at one selected position -/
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
    {a b d d' : ∀ l, R l → ℝ} {D W m : ℝ}

def centered (m : ℝ) (a : ∀ l, R l → ℝ) (l : Λ) (i : R l) := a l i - m

omit [Fintype Λ] [DecidableEq Λ] in
theorem center_zero (h : ∀ l, 𝔼 i, a l i = m) (l : Λ) :
    ∑ i, centered m a l i = 0 := by
  have hc : 𝔼 i, centered m a l i = 0 := by
    simp only [centered,expect_sub_distrib,expect_const univ_nonempty,h,sub_self]
  rw [Fintype.expect_eq_sum_div_card] at hc
  exact (div_eq_zero_iff.mp hc).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

omit [DecidableEq Λ] [∀ a, Fintype (R a)] [∀ a, Nonempty (R a)] in
theorem center (a : ∀ l, R l → ℝ) (W m : ℝ) :
    profile (W + Fintype.card Λ * m) (centered m a) = profile W a := by
  funext i
  simp only [profile,depth,centered,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem shifted (p : Λ) (ha : ∀ l, 𝔼 j, a l j = m) (hb : ∀ l, 𝔼 j, b l j = m)
    (he : ∀ l, l ≠ p → a l = b l) (hd : ∀ l, l ≠ p → d l = d' l)
    (hz : ∀ j, d p j = 0) :
    density (profile W b) (profile D d') - density (profile W a) (profile D d) =
      𝔼 j, d' p j * (W + (Fintype.card Λ - 1:ℝ) * m + b p j) := by
  have hz' : ∀ l, l ≠ p → centered m a l = centered m b l := by
    intro l hl
    funext j
    rw [centered,centered,he l hl]
  rw [←center b W m,←center a W m,switched p (center_zero ha) (center_zero hb) hz' hd hz]
  exact expect_congr rfl fun i _ => by unfold centered; ring

omit [∀ a, Nonempty (R a)] in
theorem shift_price {a : (∀ l, R l) → ℝ} (d : ∀ l, R l → ℝ) (D x : ℝ) :
    density a (profile (D+x) d) = density a (profile D d) + x * 𝔼 i, a i := by
  simp only [density,profile,show ∀ y, D+x+y = (D+y)+x from fun y => add_right_comm _ _ y,
    add_mul,expect_add_distrib,←Finset.mul_expect]

#print axioms shifted
end ErdosWoods.Comparison.Orders.Tree.Sweep.Tensor
