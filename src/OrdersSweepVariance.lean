module
public import OAI.NumberTheory.Beal.SectorTap.SweepRaise
import all OAI.NumberTheory.Beal.SectorTap.SweepRaise

/-!
# The variance bound without a loss in the number of packets

Swapping one packet in two independent samples changes the sign of
only one difference. Orthogonality then bounds an average over pairs,
and we may choose a deterministic center separately at each embedding.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal.ProbeCalculus.SectorTap
open Real Finset
open scoped BigOperators

variable {X : Type} [Fintype X] [Nonempty X] {A : Type} [Fintype A]
  {Y : Type} {w : A → ℝ} {s D : ℝ}

@[expose] public section

def Swaps (y : X → A → Y) := ∀ a, ∃ e : X × X ≃ X × X,
    (∀ x, y (e x).1 a = y x.2 a ∧ y (e x).2 a = y x.1 a) ∧
    (∀ x b, b ≠ a → y (e x).1 b = y x.1 b ∧ y (e x).2 b = y x.2 b)

omit [Nonempty X] in
theorem square_prod (f : X × X → ℝ) :
    (𝔼 x, f x) = (𝔼 x : X, 𝔼 y : X, f (x,y)) := by
  rw [←univ_product_univ,expect_product]

theorem variance {y : X → A → Y} {l : Y → ℂ} (c : A → ℂ) (hs : Swaps y)
    (hy : ∀ x a, ‖l (y x a)‖ ≤ exp (w a + s))
    (hd : ∑ a, ‖c a‖^2 * exp (2 * w a) ≤ exp (2 * D)) :
    ∃ b : ℂ, (𝔼 x : X, ‖(∑ a, c a * l (y x a)) - b‖^2) ≤ 4 * exp (D+s)^2 := by
  let f (x : X × X) (a : A) := c a * (l (y x.2 a) - l (y x.1 a))
  have he : (𝔼 x : X × X, ‖∑ a, f x a‖^2) =
      ∑ a, 𝔼 x : X × X, ‖f x a‖^2 := by
    apply Residual.flip_sum
    intro a
    obtain ⟨e,h,g⟩ := hs a
    refine ⟨e,fun x => ?_, fun x b hb => ?_⟩
    · simp only [f,(h x).1,(h x).2,← neg_sub (l (y x.2 a)),mul_neg]
    · simp only [f,(g x b hb).1,(g x b hb).2]
  have hbound : (𝔼 x : X × X, ‖∑ a, f x a‖^2) ≤ 4 * exp (D+s)^2 := by
    rw [he,←exp_nat_mul,Nat.cast_ofNat,mul_add,exp_add]
    grw [← hd]
    rw [mul_comm 4,Finset.sum_mul,Finset.sum_mul]
    apply sum_le_sum
    intro a _
    apply expect_le univ_nonempty
    intro x _
    have h := (norm_sub_le _ _).trans (add_le_add (hy x.2 a) (hy x.1 a))
    unfold f
    rw [norm_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (sq_nonneg _)).trans_eq ?_
    rw [exp_add,two_mul,two_mul,exp_add (w a),exp_add s]
    ring
  let S (t : X) := 𝔼 x : X, ‖∑ a, f (t,x) a‖^2
  obtain ⟨t,_,ht⟩ := exists_min_image univ S univ_nonempty
  have h : S t ≤ 4 * exp (D+s)^2 := by
    rw [square_prod] at hbound
    exact (expect_le_expect (s:=univ) ht).trans' (by rw [expect_const univ_nonempty]) |>.trans hbound
  refine ⟨∑ a, c a * l (y t a), ?_⟩
  simpa only [S,f,mul_sub,sum_sub_distrib] using h

end
#print axioms variance
end ErdosWoods.Comparison.Orders.Tree.Sweep
