import Three.Refine.Chosen
import Three.Refine.Ratio

/-!
# The eight translations at depth one

For a displacement supported on the depth-one coordinates, the
logarithmic cost at depth zero is at most 1/20000, and at depth
one at most 38/10000. Their sum is below 28/1000.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Refine.Box
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open w357961.w560388.w846893 (v973332)
open Volume Volume.Two Ambient Threshold

abbrev Labels := v973332 depth

theorem count : Fintype.card Labels = 17 := coordinate_count

def params (σ : ℝ) : w478944 := parameters (Fintype.card Labels) 2 3 e σ

theorem gap {σ : ℝ} (h : m ≤ σ) :
    4*(params σ).Δ + (params σ).N + 24 ≤ 13/10000*σ := by
  norm_num [params,count,parameters,lengthScale,radius,e]
  linarith only [huge σ h]

theorem order_le (β : Labels) : β.1.2 ≤ 1 := by
  have a := depth_le β.1.1
  have b := β.2
  omega

def fee (j : ℕ) : ℝ := if j = 0 then 1/20000 else 38/10000

theorem fee_product :
    (∏ β : Labels, Real.exp (fee β.1.2)) ≤ Real.exp (28/1000) := by
  change (∏ β : G.w036615 depth, Real.exp (fee β.1.2)) ≤ _
  rw [coordinate_prod (fun j => Real.exp (fee j)), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  norm_num [fee]

def shift (σ : ℝ) (I : Finset Labels) (β : Labels) : ℝ :=
  if β ∈ I then (⌈(params σ).N⌉₊:ℝ) else 0

def upperOnly (I : Finset Labels) : Prop := ∀ β ∈ I, β.1.2 = 1

theorem variance {σ : ℝ} (h : m ≤ σ) (I : Finset Labels) (hI : upperOnly I) (β : Labels) :
    2 * (params σ).A * ((params σ).Δ + 6 + shift σ I β) + (2 * (params σ).Δ)^2 ≤
      2 * (((w957165 depth β:ℝ)+1)*σ^2) * (fee β.1.2 - 1/100000) := by
  have hσ : 0 ≤ σ := by linarith only [huge σ h]
  have h2 := mul_le_mul_of_nonneg_left (huge σ h) hσ
  by_cases hb : β.1.2 = 0
  · have hk : β ∉ I := fun hi => by have := hI β hi; omega
    norm_num [w957165, hb,shift,hk,params,count,parameters,lengthScale,radius,e,fee]
    linarith only [h2,hσ]
  · have hj : β.1.2 = 1 := by have := order_le β;omega
    have hn : 0 ≤ (params σ).N := by
      norm_num [params,count,parameters,lengthScale]
      positivity
    have hk : shift σ I β ≤ (params σ).N + 1 := by
      unfold shift
      split_ifs
      · exact (Nat.ceil_lt_add_one hn).le
      · linarith only [hn]
    have k := mul_le_mul_of_nonneg_left hk hσ
    norm_num [w957165,hj,params,count,parameters,lengthScale,radius,e,fee] at k ⊢
    linarith only [h2,hσ,k]

end ErdosWoods.Three.Refine.Box
