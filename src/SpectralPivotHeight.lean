import SpectralPivotAssignment

/-!
# A common prime scale above all elimination denominators
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

theorem denominator_bound (x : 𝓞 E) {B : ℝ}
    (hx : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ B) :
    |(Algebra.norm ℤ x:ℝ)| ≤ B ^ Module.finrank ℚ E := by
  have he : |(Algebra.norm ℤ x:ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x:E))‖ := by
    rw [← Algebra.coe_norm_int,map_intCast,Complex.norm_intCast]
  rw [he,Algebra.norm_eq_prod_embeddings,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hx σ.toRingHom)).trans_eq ?_
  rw [prod_const,card_univ,AlgHom.card]

theorem height_small (n e : ℕ) :
    ∀ᶠ G : ℝ in atTop, (rowHeight n (G^4))^e < exp (G^6) := by
  let c : ℝ := 2 * e * 2^n
  filter_upwards [eventually_gt_atTop c,eventually_gt_atTop (1:ℝ)] with G hc hG
  have hp : 0 < G := by linarith
  rw [rowHeight,← exp_nat_mul,exp_lt_exp]
  calc
    _ ≤ c * G^4 := by
      have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hG.le (n:=4))
        (show 0 ≤ (e:ℝ)*2^n by positivity)
      unfold c
      linarith only [hh, Nat.cast_nonneg (α:=ℝ) e]
    _ < G * G^4 := mul_lt_mul_of_pos_right hc (by positivity)
    _ ≤ G^6 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hG.le (by decide)

omit [LinearOrder R] in
theorem short_denominators :
    ∀ᶠ G : ℝ in atTop, ∀ C : Matrix R R (𝓞 E),
      Short C (rowHeight (Fintype.card R) (G^4)) →
        ∀ i, |(Algebra.norm ℤ (C i i):ℝ)| < exp (G^6) := by
  filter_upwards [height_small (Fintype.card R) (Module.finrank ℚ E)] with G h
  intro C hc i
  exact (denominator_bound _ (fun σ => hc σ i i)).trans_lt h

#print axioms short_denominators

end ErdosWoods.Comparison.Orders.Metric
