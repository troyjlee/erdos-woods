import SpectralMixedFace
import SpectralOppositeBudget

/-!
# The selected mixed price with an explicit error vanishing in the reserve shift
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric.Mixed
open Finset NumberField Real Matrix
open scoped Classical
open OAI.NumberTheory.Beal Tree.Sweep
variable {K R : Type} [Field K] [NumberField K] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 K)) (S : R → ℝ) (D : ℝ) (h : R → ℝ) (H : ℝ)

open ErdosWoods.Comparison.Orders.Tree Tree.Tiling Tree.Tiling.Palette
variable {ι : Type} [Fintype ι] {s : Shape} {k : ℕ} {P : Nat.Primes}
  {Z : Mesh ι} {C : Pattern K s k ι} {sym : R ⊕ R → Fin (k+1)}
  {cost : R ⊕ R → ℝ} {G : ℝ}

variable (hm : M.det = 1) (hs : ∀ i, 1 ≤ S i)
  (hM : Short M (exp (G^4))) (hS : ∀ i, |log (S i)| ≤ G)
  (hD : |D| ≤ G) (hg : 1 ≤ G) (hi : Fintype.card (R ⊕ R) ≤ G)
  (hh : Antitone h) (hr : ∀ i, h i ∈ Set.Icc 0 H) (hH : 0 ≤ H)
  (hc : column Z C sym cost = fun i => log (scales S D i))
  (hb : ∀ a l i, multiplicity C sym a l (Sum.inr i) = 0)

def error (R K : Type) [Fintype R] [Field K] [NumberField K] (H D : ℝ) :=
  Fintype.card R * (H * (Module.finrank ℚ K * loss D))

theorem loss_small : Filter.Tendsto loss Filter.atTop (nhds 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  unfold loss
  simpa [Function.comp_def] using h.div_const 2

omit [LinearOrder R] in
theorem error_small : Filter.Tendsto (error R K H) Filter.atTop (nhds 0) := by
  unfold error
  simpa only [mul_zero] using (((loss_small.const_mul (Module.finrank ℚ K:ℝ)).const_mul H).const_mul
    (Fintype.card R:ℝ))

include hm hs in
theorem upper (i : R) : (∑ σ, logs M S D (Sum.inl i) σ) ≤
    Opposite.logs M S i + Module.finrank ℚ K * loss D := by
  refine le_trans (sum_le_sum fun σ _ => active M S D hm hs i σ) ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card,Opposite.logs]
  exact le_rfl

theorem face_upper (b : ℝ) :
    let F := face M S D h H hm hs hM hS hD hg hi hh hr hH hc hb P
    (∑ i, F.depth i * (b + F.profit i)) ≤
    (∑ i, h i * (b + Opposite.logs M S i)) + error R K H D := by
  intro F
  have he : error R K H D = ∑ _ : R, H * (Module.finrank ℚ K * loss D) := by
    rw [error,sum_const,card_univ,nsmul_eq_mul]
  rw [he,←sum_add_distrib,Fintype.sum_sum_type]
  have hu (i : R) : F.depth (Sum.inr i) = 0 := rfl
  change (∑ i, h i * (b + F.profit (Sum.inl i))) +
    (∑ i, F.depth (Sum.inr i) * (b + F.profit (Sum.inr i))) ≤ _
  simp only [hu,zero_mul,sum_const_zero,add_zero]
  refine sum_le_sum fun i _ => ?_
  have hl := upper M S D hm hs i
  rw [← active_profit M S D h H hm hs hM hS hD hg hi hh hr hH hc hb (P:=P)] at hl
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (hr i).1) ?_
  rw [←add_assoc,mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hr i).2
    (mul_nonneg (Nat.cast_nonneg _) (loss_pos D).le))

#print axioms face_upper
#print axioms error_small

end ErdosWoods.Comparison.Orders.Metric.Mixed
