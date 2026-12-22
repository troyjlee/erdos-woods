import OrdersSweepProduct

/-!
# A deterministic center and an independent noise coordinate

The additive constant in the price of a noisy congruence class is
independent of the size of the packet array.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Real
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {m : ℕ} [NeZero m]
  {X : Type} [Fintype X] [Nonempty X] {Y : Type} [Fintype Y] [Nonempty Y]
  {A : Type} [Fintype A]
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Env X} {I : Sector} {t h : ℝ}

variable {Q : Read L (fun _ => E)}


variable {w : A → ℝ} {q D : ℝ} {y : X → A → 𝓞 K}
  {r : X → 𝓞 K} {z : Y → 𝓞 K}


theorem perturb {f : X → ℂ} {g : Y → ℂ}
    (hf : (𝔼 x, ‖f x‖^2) ≤ 4 * exp D ^ 2)
    (hg : ∀ y, ‖g y‖ ≤ exp (D-log m)) :
    (𝔼 x : X × Y, ‖f x.1 / (m:ℂ) + g x.2‖^2) ≤ exp (D-log m+3) ^ 2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hr : exp D = exp (D-log m) * (m:ℝ) := by
    rw [exp_sub,exp_log hp,div_mul_cancel₀ _ hp.ne']
  have h : (𝔼 x, ‖f x / (m:ℂ)‖^2) ≤ 4 * exp (D-log m) ^ 2 := by
    simp_rw [norm_div,Complex.norm_natCast,div_pow,div_eq_mul_inv,← Finset.expect_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact hf.trans_eq (by nth_rw 1 [hr];ring)
  refine (Finset.expect_le_expect fun x _ =>
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
      (add_le_add le_rfl (hg x.2))) 2).trans
    (show _ ≤ 2 * ‖f x.1 / (m:ℂ)‖^2 + 2 * exp (D-log m)^2 from by
      nlinarith only [sq_nonneg (‖f x.1 / (m:ℂ)‖ - exp (D-log m))])).trans ?_
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty,
    exp_add (D-log m),mul_pow]
  have h3 : (4:ℝ) ≤ exp 3 := by linarith only [Real.add_one_le_exp 3]
  nlinarith only [h,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h3 2) (sq_nonneg (exp (D-log m))),
    sq_nonneg (exp (D-log m))]

def noisy (m : ℕ) (r : X → 𝓞 K) (z : Y → 𝓞 K) (x : X × Y) :=
  r x.1 + (m:𝓞 K)*z x.2

omit [NumberField K] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem noisy_residual (x : X × Y) (σ : Emb K) (p : Emb K → ℂ) :
    residual m (noisy m r z x) p σ = residual m (r x.1) p σ + σ (z x.2) := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  change (f (r x.1 + m*z x.2)-p σ) / m = (f (r x.1)-p σ) / m + f (z x.2)
  rw [map_add,map_mul,map_natCast,add_sub_right_comm,add_div,
    mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne m)]

#print axioms perturb
end ErdosWoods.Comparison.Orders.Tree.Sweep
