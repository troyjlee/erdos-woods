import SpectralMeanNode

/-!
# Batch inequality with one shared root mean square upper bound
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cascade
open scoped ComplexConjugate Classical Topology BigOperators
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : ℚ}
    (r : Radicals t E)
variable {D : Type} {g : D → Gal(E/ℚ)} {B : D → Band}
variable [Fintype D]
local notation "ΣE" => E →+* ℂ
namespace Readings
variable (a : Readings g B)
open Filter

def Fits (e Y δ : ℝ) : Prop :=
  a.surcharge e Y ≤ meanFee g B + Axis.total B * log (2*π)/2 + δ

include r in
theorem along (h : Separated g B) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : Readings g B, ∀ {ι : Type} {l : Filter ι} {e Y : ι → ℝ},
      Tendsto e l (𝓝 0) → Tendsto (fun i => e i * Y i) l (𝓝 0) →
      Tendsto Y l atTop → ∀ᶠ i in l, a.Fits (e i) (Y i) δ := by
  obtain ⟨A,hA⟩ := obtain_readings r h (half_pos hd)
  refine ⟨A,?_⟩
  intro ι l e Y he ht hy
  unfold Fits
  exact (A.surcharge_limit he ht hy).eventually_le_const (hA.trans_lt (by linarith))

variable {e Y δ : ℝ} {X b : Type} [Fintype X] [Fintype b] [Nonempty b]
    (he : 0 ≤ e) (x : b → X → E)

theorem mean_le (h : a.Fits e Y δ) (hp : (𝔼 k, energy (x k)) ≤ exp Y ^ 2) :
    (𝔼 k, a.meanNode he (x k) Y) ≤
      meanFee g B + Axis.total B * (Y + log (2*π*exp 1)/2) + δ := by
  simp only [mean_node,expect_add_distrib,expect_const univ_nonempty,
    div_eq_mul_inv,←expect_mul,←mul_expect]
  have hm : exp (-2*Y) * Axis.total B * (𝔼 k, energy (x k)) ≤ Axis.total B := by
    refine (mul_le_mul_of_nonneg_left hp
      (mul_nonneg (exp_pos _).le (Axis.total_nonneg _))).trans_eq ?_
    rw [mul_right_comm, sq,←exp_add,←exp_add,show -2 * Y + (Y + Y) = 0 by ring,
      exp_zero,one_mul]
  rw [log_mul (by positivity : 2*π ≠ 0) (exp_pos _).ne',log_exp]
  unfold Fits at h
  linarith only [hm,h]

theorem sum_le (h : a.Fits e Y δ) (hp : (𝔼 k, energy (x k)) ≤ exp Y ^ 2) :
    (∑ k, a.meanNode he (x k) Y) ≤ Fintype.card b *
      (meanFee g B + Axis.total B * (Y + log (2*π*exp 1)/2) + δ) := by
  have h' := a.mean_le he x h hp
  rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ (by positivity)] at h'
  exact h'.trans_eq (mul_comm _ _)

#print axioms along
#print axioms sum_le
end Readings

end ErdosWoods.Comparison.Orders.Radicals
