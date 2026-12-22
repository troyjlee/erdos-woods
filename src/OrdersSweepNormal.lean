import OrdersSweepDiscrepancy

/-! # Packet normalization, prior subtraction and calibration -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep

open Real Finset
open scoped Classical BigOperators

variable {R : Type} [Fintype R] [Nonempty R]
variable {a x y : R → ℝ} {f : (R → ℝ) → ℝ}
variable {p : R → Finset R} {T ε δ B V L : ℝ}

variable {Y : Type} [Fintype Y] {g : Y → ℝ → ℝ} {unit head : ℝ}
variable {ref : Y → ℝ} {c : R → ℝ}

def normalized (unit head : ℝ) (f : (R → ℝ) → ℝ) (x : R → ℝ) :=
  f x / (unit * Fintype.card R) - head

theorem normalize_uniform (hu : 0 < unit) (hcard : Fintype.card Y = Fintype.card R)
    (ha : ∑ i, a i = ∑ j, ref j)
    (hfull : ∀ t, f (fun _ => t) = ∑ j, g j t)
    (hg : ∀ j t, 0 ≤ t → t ≤ T → |g j t - unit * (head + t*ref j)| ≤ unit*ε)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T) :
    |discrepancy (normalized unit head f) a (fun _ => t)| ≤ ε := by
  have h : |∑ j, (g j t - unit * (head + t*ref j))| ≤ ∑ _ : Y, unit*ε :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hg j t ht ht')
  rw [sum_sub_distrib,←Finset.mul_sum,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,←Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,hcard,←ha] at h
  have hr : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [discrepancy,normalized,density,hfull,Fintype.expect_eq_sum_div_card,
    ←Finset.mul_sum,abs_le]
  constructor <;> field_simp <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem normalize_paid (hu : 0 < unit) (hc : ∀ i, c i ≤ a i + L)
    (h : x ≤ y)
    (hs : f y ≤ f x + unit * ∑ i, (y i-x i) * c i) :
    normalized unit head f y ≤ normalized unit head f x +
      𝔼 i, (y i-x i) * (a i + L) := by
  have hv : f y ≤ f x + unit * ∑ i, (y i-x i) * (a i + L) :=
    hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (sub_nonneg.mpr (h i))) hu.le))
  have hr : (0:ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  rw [normalized,normalized,Fintype.expect_eq_sum_div_card]
  field_simp
  linarith only [hv]

theorem normalize_accurate (hu : 0 < unit) (hcard : Fintype.card Y = Fintype.card R)
    (ha : ∑ i, a i = ∑ j, ref j)
    (hV : 0 ≤ V) (hL : 0 ≤ L) (ha' : ∀ i, a i ≤ V) (hc : ∀ i, c i ≤ a i+L)
    (hfull : ∀ t, f (fun _ => t) = ∑ j, g j t)
    (hg : ∀ j t, 0 ≤ t → t ≤ T → |g j t - unit * (head + t*ref j)| ≤ unit*ε)
    (hm : Monotone f)
    (hs : ∀ x y, valid p T x → valid p T y → x ≤ y →
      f y ≤ f x + unit * ∑ i, (y i-x i) * c i) :
    Accurate p T ε V L (normalized unit head f) a := by
  refine ⟨ha',hV,hL,normalize_uniform hu hcard ha hfull hg,?_,?_⟩
  · exact fun _ _ _ _ h =>
      sub_le_sub (div_le_div_of_nonneg_right (hm h) (by positivity)) le_rfl
  · exact fun x y hx hy h => normalize_paid hu hc h (hs x y hx hy h)

#print axioms normalize_accurate
end ErdosWoods.Comparison.Orders.Tree.Sweep
