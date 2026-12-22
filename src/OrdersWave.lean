import OrdersSplitting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite Fourier exclusion on a half-line

Adding a half-period and averaging removes one prescribed nonzero
frequency exactly. This lets us place translations as far out as
necessary using only a finite independence condition.
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Phase
open Real Finset
open scoped Classical

variable {ι : Type} {m : ℕ} {R δ z x y t : ℝ}

def wave (x : ℝ) : ℂ := Complex.exp ((2*π*x:ℝ) * Complex.I)

@[simp] theorem wave_zero : wave 0 = 1 := by simp [wave]

@[simp] theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem wave_sub (x y : ℝ) : wave (x-y) = wave x / wave y := by
  simp only [wave,mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem wave_half : wave (1/2) = -1 := by
  rw [wave,show 2*π*(1/2) = π by ring,Complex.exp_pi_mul_I]

theorem wave_int (k : ℤ) : wave k = 1 := by
  rw [wave,show (((2*π*k:ℝ):ℂ)*Complex.I) = k*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

theorem wave_nat (x : ℝ) (k : ℕ) : wave (k*x) = wave x ^ k := by
  rw [wave,wave,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem wave_sum {X : Type} (s : Finset X) (f : X → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,wave_add,ih]

theorem remove (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, a i ≠ 0)
    (c : ι → ℂ) (b : ℂ) (N : ℝ)
    (h : ∀ t ≥ N, ‖b + ∑ i ∈ s, c i * wave (a i*t)‖ ≤ R) :
    ‖b‖ ≤ R := by
  induction s using Finset.induction_on generalizing c N with
  | empty => simpa using h N le_rfl
  | @insert i s hi ih =>
    let u := (1/2)/a i
    let d (j : ι) := (c j + c j * wave (a j*u))/2
    have hui : a i * u = 1/2 :=
      mul_div_cancel₀ _ (ha i (mem_insert_self ..))
    have eq (t : ℝ) :
        b + ∑ j ∈ s, d j * wave (a j*t) =
          ((b + ∑ j ∈ insert i s, c j * wave (a j*t)) +
            (b + ∑ j ∈ insert i s, c j * wave (a j*(t+u))))/2 := by
      have e : ∑ j ∈ s, d j * wave (a j*t) =
          ((∑ j ∈ s, c j * wave (a j*t)) + ∑ j ∈ s, c j * wave (a j*(t+u)))/2 := by
        rw [← sum_add_distrib,sum_div]
        exact sum_congr rfl fun j _ => by rw [show a j*(t+u) = _ from mul_add _ _ _,wave_add]; unfold d; ring
      rw [e,sum_insert hi,sum_insert hi,mul_add (a i) t u,hui,wave_add,wave_half]
      ring
    refine ih (fun j hj => ha j (mem_insert_of_mem hj)) d (max N (N-u)) ?_
    intro t ht
    rw [eq,norm_div]
    have h₁ := h t (le_trans (le_max_left ..) ht)
    have h₂ := h (t+u) (sub_le_iff_le_add.mp (le_trans (le_max_right ..) ht))
    exact le_trans (div_le_div_of_nonneg_right
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _)) (by norm_num)

#print axioms remove
end ErdosWoods.Comparison.Orders.Tree.Phase
