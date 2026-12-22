import OrdersNearest
import Mathlib.NumberTheory.NumberField.House

/-!
# A quantitative escape lemma for prime divisors over a number field

If a progression has comparable size between n³ and n⁴ at every
infinite embedding, its first n terms have at least n/4 different
prime ideal divisors. The proof needs no prime-counting theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Real
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
variable {p : ℕ} {ι : Type} [Fintype ι]

open Finset

namespace Progression
variable (v : FinPlace K) {n j i : ℕ}


variable {x : ℕ → 𝓞 K} {T : Finset (FinPlace K)} {D : ℕ}
    {j₀ : FinPlace K → ℕ}

private def main (x : ℕ → 𝓞 K) (n : ℕ) := ∏ i ∈ range n, (x i : K)
private def loss (x : ℕ → 𝓞 K) (n : ℕ) (T : Finset (FinPlace K)) (j₀ : FinPlace K → ℕ) :=
  (n.factorial : K)^2 * ∏ w ∈ T, (x (j₀ w) : K)

private theorem local_bound (ha : ∀ i j, (x i : K) - x j = D * ((i:K)-j))
    (hd : v.abv D ≠ 1 → ∀ i, v.abv (x i : K) = 1)
    (hj : ∀ w, j₀ w < n)
    (hm : ∀ w : FinPlace K, ∀ i < n, w.abv (x (j₀ w) : K) ≤ w.abv (x i : K))
    (hc : ∀ i < n, (x i) ∈ v.asIdeal → v ∈ T) :
    v.abv (loss x n T j₀) ≤ v.abv (main x n) := by
  have easy : v.abv (loss x n T j₀) ≤ 1 := by
    rw [loss,map_mul,map_prod,map_pow]
    apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => AbsoluteValue.nonneg ..)
      (pow_le_one₀ (AbsoluteValue.nonneg ..) (by
        simpa using v.abv_le_one (n.factorial : 𝓞 K)))).trans
    exact prod_le_one₀ (fun _ _ => AbsoluteValue.nonneg ..) (fun _ _ => v.abv_le_one _)
  rw [main,map_prod]
  by_cases hv : v ∈ T
  · by_cases hu : v.abv D = 1
    · rw [loss,map_mul,map_pow,map_prod]
      refine le_trans ?_ (nearest v (x:=fun i => (x i:K)) (hj v) (fun i => ha i _) hu (hm v))
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa using prod_le_prod_of_subset_of_le_one₀
        (f:=fun w => v.abv (x (j₀ w) : K)) (singleton_subset_iff.mpr hv)
        (fun _ _ => AbsoluteValue.nonneg ..) (fun _ _ _ => v.abv_le_one _)
    simpa only [hd hu,prod_const_one] using easy
  rw [prod_eq_one (fun i hi => (v.abv_eq_one_iff _).mpr
    (fun h => hv (hc i (mem_range.mp hi) h)))]
  exact easy

omit [NumberField K] in
private theorem strict (hn : 1 < n) (ht : 4*T.card < n) (hj : ∀ w, j₀ w < n)
    (hs : ∀ i < n, ∀ σ : K →+* ℂ, (n:ℝ)^3 ≤ ‖σ (x i:K)‖ ∧ ‖σ (x i:K)‖ ≤ (n:ℝ)^4)
    (σ : K →+* ℂ) :
    ‖σ (loss x n T j₀)‖ < ‖σ (main x n)‖ := by
  have hr : 1 < (n:ℝ) := by exact_mod_cast hn
  simp only [main,loss,map_mul,map_pow,map_prod,map_natCast,norm_mul,norm_pow,norm_prod,
    Complex.norm_natCast]
  calc
    _ ≤ ((n:ℝ)^n)^2 * ∏ _w ∈ T, (n:ℝ)^4 := by
      refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _)
        (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => (hs _ (hj w) σ).2))
          (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact_mod_cast Nat.factorial_le_pow n
    _ < ∏ _i ∈ range n, (n:ℝ)^3 := by
      rw [prod_const,prod_const,card_range,← pow_mul,← pow_mul,← pow_mul,← pow_add]
      exact pow_lt_pow_right₀ hr (by omega)
    _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => (hs i (mem_range.mp hi) σ).1)

theorem escape (hn : 1 < n) (ht : 4*T.card < n)
    (ha : ∀ i j, (x i : K) - x j = D * ((i:K)-j))
    (hd : ∀ v : FinPlace K, v.abv D ≠ 1 → ∀ i, v.abv (x i : K) = 1)
    (hs : ∀ i < n, ∀ σ : K →+* ℂ, (n:ℝ)^3 ≤ ‖σ (x i:K)‖ ∧ ‖σ (x i:K)‖ ≤ (n:ℝ)^4) :
    ∃ v : FinPlace K, v ∉ T ∧ ∃ i < n, x i ∈ v.asIdeal := by
  by_contra! he
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nz (i : ℕ) (hi : i ∈ range n) : (x i:K) ≠ 0 := by
    intro h
    have hl := (hs i (mem_range.mp hi) Classical.ofNonempty).1
    simp [h] at hl
    exact hl.not_gt (by positivity)
  choose j₀ hj hm using fun v : FinPlace K =>
    exists_min_image (range n) (fun i => v.abv (x i:K)) (nonempty_range_iff.mpr (by omega))
  have hj' (v : FinPlace K) := mem_range.mp (hj v)
  have hP : main x n ≠ 0 := prod_ne_zero_iff.mpr nz
  have hQ : loss x n T j₀ ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (prod_ne_zero_iff.mpr fun w _ => nz _ (hj w))
  have hi : IsIntegral ℤ (loss x n T j₀ / main x n) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    rw [map_div₀,div_le_one (v.abv.pos hP)]
    exact local_bound v ha (hd v) hj' (fun w i h => hm w i (mem_range.mpr h))
      (fun i hi h => by_contra fun hv => he v hv i hi h)
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm
    (α:=⟨_,hi⟩) (fun h => div_ne_zero hQ hP (congrArg Subtype.val h))
  change 1 ≤ ‖σ (loss x n T j₀ / main x n)‖ at hσ
  rw [map_div₀,norm_div,one_le_div (norm_pos_iff.mpr ((map_ne_zero σ).mpr hP))] at hσ
  exact (strict hn ht hj' hs σ).not_ge hσ

#print axioms escape
end Progression
end ErdosWoods.Comparison.Orders.Tree
