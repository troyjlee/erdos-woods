import SelectedNullMargins

/-!
# Uniform estimates once parent counts and tree depths have been chosen
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Filtration.Clip




variable {T δ : ℝ} {C m K d k a l Z M : ℕ}

def allowance (C m : ℕ) : ℝ := (m:ℝ)*spanRate C

lemma allowance_nonneg (C m : ℕ) : 0 ≤ allowance C m :=
  mul_nonneg (by positivity) (spanRate_nonneg C)

theorem residual_price {W : ℝ} (hc : 0 ≤ T) (hd : (K:ℝ)*d ≤ allowance C m)
    (hk : 0 < K) (h : W ≤ T * (d:ℝ)^2 + allowance C m ^2 * (2*δ)) :
    W ≤ allowance C m ^2 * tailRate T δ K := by
  refine h.trans ?_
  rw [tailRate,mul_add]
  refine add_le_add ?_ le_rfl
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = T * ((K:ℝ)*d)^2 := by ring
    _ ≤ T * allowance C m ^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _) hc
    _ = _ := mul_comm ..

theorem difference_price {w x y : ℝ} (he : 0 ≤ δ)
    (hm : (M:ℝ) ≤ allowance C m) (hd : (d:ℝ) ≤ allowance C m)
    (hp : |x| ≤ δ * (M:ℝ)^2) (h : |w - x - y| ≤ δ*M*d) :
    |w-y| ≤ allowance C m ^2 * (2*δ) := by
  have h₁ := hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) he)
  have h₂ : |w-x-y| ≤ δ * allowance C m * allowance C m :=
    h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm he) hd (by positivity)
      (mul_nonneg he (allowance_nonneg ..)))
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

theorem dispersion_price {W u v : ℝ} (hk : 1 ≤ k)
    (hc : 0 ≤ T) (he : 0 ≤ δ) (hs : Z = (2^k-1)*2^l) (hz : (Z:ℝ) ≤ allowance C m)
    (hu : u ≤ T) (hv : |v - Z^2*u| ≤ allowance C m ^2 * (2*δ))
    (hw : W ≤ (Z:ℝ) * 2^(k+l) * u + 2^k * (2^a * 2^l)^2 * δ) :
    W - v ≤ allowance C m ^2 * excess T δ k a := by
  let b := 2^k-1
  have ht : k < 2^k := Nat.lt_two_pow_self
  have hb : 0 < b := by unfold b; omega
  have hb₁ : (2:ℝ)^k = b+1 := by
    exact_mod_cast (show 2^k = b+1 by unfold b;omega)
  have hz' : (Z:ℝ) = b * (2:ℝ)^l := by exact_mod_cast hs
  have hl : (2:ℝ)^l ≤ allowance C m :=
    le_trans (show (2:ℝ)^l ≤ Z by rw [hz']; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hb)) hz
  have h₁ : (Z:ℝ)*2^(k+l)*u - Z^2*u ≤ allowance C m ^2 * (T/b) := by
    rw [pow_add,hb₁]
    calc
      _ = (Z:ℝ)^2 * u / b := by rw [hz'];field_simp;ring
      _ ≤ allowance C m ^2 * T / b := div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hz 2) hc)) (by positivity)
      _ = _ := mul_div_assoc ..
  have h₂ : 2^k * (2^a * (2:ℝ)^l)^2 * δ ≤ allowance C m^2 * (δ * pureRate k a) := by
    unfold pureRate
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (mul_le_mul_of_nonneg_left hl (show 0 ≤ (2:ℝ)^a by positivity)) 2)
      (show 0 ≤ (2:ℝ)^k by positivity)) he).trans (le_of_eq (by ring))
  rw [abs_le] at hv
  unfold excess
  change _ ≤ _ * (T/b + _)
  linear_combination hw + h₁ + h₂ + hv.1

#print axioms dispersion_price
end ErdosWoods.Comparison.Orders.Null
