import SelectedMetricLattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Integral multiples of all rows at one scale
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real
open scoped Classical ComplexConjugate

variable {E : Type} [Field E] [NumberField E]

open Filter
variable {R ρ : Type} [Fintype R] [Fintype ρ]

theorem clear (L : ρ → R → E) :
    ∃ d : ℕ, 0 < d ∧ ∀ i j, IsIntegral ℤ ((d:E) * L i j) := by
  obtain ⟨k,hk,h⟩ := exists_integral_multiples ℤ ℚ
    (univ.image (fun z : ρ × R => L z.1 z.2))
  refine ⟨k.natAbs,Int.natAbs_pos.mpr hk,fun i j => ?_⟩
  have ht := h (L i j) (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
  rw [← nsmul_eq_mul,← natCast_zsmul,Int.natCast_natAbs]
  rcases le_total 0 k with hp|hp
  · rwa [abs_of_nonneg hp]
  · rw [abs_of_nonpos hp,neg_smul]; exact ht.neg

theorem multiples (L : ρ → R → E) (x : ρ → ℝ) (hx : ∀ i, 0 < x i) :
    ∀ᶠ T : ℝ in atTop, ∃ a : ρ → 𝓞 E, (∀ i, a i ≠ 0) ∧
      (∀ i j, IsIntegral ℤ ((a i:E) * L i j)) ∧
      (∀ (σ : E →+* ℂ) i, T*x i/2 ≤ ‖σ (a i:E)‖ ∧ ‖σ (a i:E)‖ ≤ T*x i) := by
  obtain ⟨d,hd,hL⟩ := clear L
  have hb : ∀ᶠ T : ℝ in atTop, ∀ i, 2*d ≤ T*x i := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_ge_atTop (2*d / x i)).mono fun T h => (div_le_iff₀ (hx i)).mp h
  filter_upwards [hb,eventually_gt_atTop 0] with T h hT
  let N (i : ρ) := ⌊T*x i / d⌋₊
  have hd' : 0 < (d:ℝ) := by positivity
  have ht (i : ρ) : T*x i / 2 ≤ (N i:ℝ)*d ∧ (N i:ℝ)*d ≤ T*x i := by
    have hi := hx i
    have ha : T*x i < ((N i:ℝ)+1)*d := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
    exact ⟨by linarith [h i], (le_div_iff₀ hd').mp (Nat.floor_le (by positivity))⟩
  refine ⟨fun i => N i * d,?_,?_,?_⟩
  · intro i
    have hpos := hx i
    have h' : 0 < (N i:ℝ) * d := lt_of_lt_of_le (by positivity) (ht i).1
    change (N i:𝓞 E) * d ≠ 0
    exact_mod_cast h'.ne'
  · intro i j
    change IsIntegral ℤ ((algebraMap (𝓞 E) E) (↑(N i) * d) * L i j)
    rw [map_mul,map_natCast,map_natCast,mul_assoc,← nsmul_eq_mul]
    exact (hL i j).nsmul (N i)
  · intro σ i
    change _ ≤ ‖σ ((algebraMap (𝓞 E) E) (↑(N i) * d))‖ ∧ ‖σ ((algebraMap (𝓞 E) E)
      (↑(N i) * d))‖ ≤ _
    simpa [norm_mul] using ht i

theorem log_range {T b Λ z : ℝ} (hT : 0 < T) (hΛ : 0 < Λ)
    (h : T*(exp b / Λ)/2 ≤ z ∧ z ≤ T*(exp b / Λ)) :
    |log z - (log T + b - log Λ)| ≤ 1 := by
  have h₁ := Real.log_le_log (by positivity) h.1
  have h₂ := Real.log_le_log (lt_of_lt_of_le (by positivity) h.1) h.2
  have h₃ := Real.log_le_log (by positivity) Real.exp_one_gt_two.le
  rw [Real.log_exp] at h₃
  rw [log_div (by positivity) (by positivity)] at h₁
  rw [log_mul hT.ne' (by positivity),log_div (by positivity) hΛ.ne',log_exp] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

#print axioms multiples
#print axioms log_range
end ErdosWoods.Comparison.Orders.Metric
