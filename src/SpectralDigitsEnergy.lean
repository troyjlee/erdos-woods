import SpectralLeafPrice
import SpectralUniformMap
import OrdersShaping

/-!
# Control the marker energy after the integral digit stages
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals.Active
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Orders.Tree Cone
open scoped Classical BigOperators
variable {E : Type} [Field E] [NumberField E] {L : Shape} {η : ℝ}
    {X : Type} [Fintype X] {A : Env X} {I : Sector} {q : Direction η L I}
    {n : ℕ} (z : Raw E (Fin n) A q) (l : L.Leaf)
    {Z : Type} [Fintype Z] (x : Z → Fin n → 𝓞 E) {p : X → Z}
    {m : ℕ} {C B Y W : ℝ}

theorem power_le (hp : UniformMap p)
    (h : ∀ u k (σ : E →+* ℂ), ‖σ (z.val l k u:E)‖ ≤
      m * (‖σ (x (p u) k:E)‖ + B))
    (hx : (𝔼 y, Width.power B (x y)) ≤ exp W^2)
    (hY : m * exp W ≤ exp Y) : Energy l z Y := by
  unfold Energy Readings.energy
  rw [expect_comm]
  refine le_trans (b := (m:ℝ)^2 * (𝔼 y, Width.power B (x y))) ?_ ?_
  · rw [←hp.average (fun y => Width.power B (x y)),mul_expect]
    refine expect_le_expect fun u _ => ?_
    rw [Width.power,mul_expect]
    refine expect_le_expect fun k _ => ?_
    rw [mul_expect]
    refine expect_le_expect fun σ _ => ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (h u k σ) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans ?_
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by positivity) hY 2

theorem after_digits (hp : UniformMap p) (hm : 0 < m) (hC : 0 ≤ C)
    (h : ∀ u k (σ : E →+* ℂ), ‖σ (z.val l k u:E) - (m:ℂ) * σ (x (p u) k:E)‖ ≤
      2 * ((m:ℝ)-1) * C)
    (hx : (𝔼 y, Width.power (2*C) (x y)) ≤ exp W^2)
    (hY : W + log m ≤ Y) : Energy l z Y := by
  refine power_le z l x hp (m:=m) ?_ hx ?_
  · intro u k σ
    have h₀ := norm_sub_le (σ (z.val l k u:E) - (m:ℂ) * σ (x (p u) k:E))
      (-(m:ℂ) * σ (x (p u) k:E))
    rw [neg_mul,sub_neg_eq_add,sub_add_cancel,norm_neg,norm_mul,Complex.norm_natCast] at h₀
    linarith only [h u k σ,h₀,hC]
  · rw [mul_comm,←exp_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ)),←exp_add]
    exact exp_le_exp.mpr hY

#print axioms after_digits
end ErdosWoods.Comparison.Orders.Radicals.Active
