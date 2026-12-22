import SelectedNullEnergy
import SelectedNullFlux

/-!
# Cell calculus for spectral kernels

The rectangular kernel is continuous at every endpoint. Differentiating
in the interior of a unit cell isolates the two logarithms of 1±z/m.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real

theorem finite_slope (f d : ℝ → ℝ) (S : Finset ℝ) {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hd : ∀ z ∈ Set.Ioo a b, z ∉ S → HasDerivAt f (d z) z) :
    ∃ z ∈ Set.Ioo a b, z ∉ S ∧ |f b - f a| ≤ |d z| * (b-a) := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f d hab hf
      (fun x hx => hd x hx (notMem_empty _))
    refine ⟨z,hz,notMem_empty _,le_of_eq ?_⟩
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  | @insert t S ht ih =>
    by_cases hm : t ∈ Set.Ioo a b
    · obtain ⟨x,hx,hx',hx''⟩ := ih hm.1 (hf.mono (Set.Icc_subset_Icc_right hm.2.le))
        (fun z hz hz' => hd z ⟨hz.1,hz.2.trans hm.2⟩
          (by simp [hz.2.ne,hz']))
      obtain ⟨y,hy,hy',hy''⟩ := ih hm.2 (hf.mono (Set.Icc_subset_Icc_left hm.1.le))
        (fun z hz hz' => hd z ⟨hm.1.trans hz.1,hz.2⟩
          (by simp [hz.1.ne',hz']))
      have he := (abs_sub_le (f b) (f t) (f a)).trans (add_le_add hy'' hx'')
      rcases le_total |d x| |d y| with h|h
      · refine ⟨y,⟨hm.1.trans hy.1,hy.2⟩,by simp [hy.1.ne',hy'],he.trans ?_⟩
        linarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hm.1).le]
      refine ⟨x,⟨hx.1,hx.2.trans hm.2⟩,by simp [hx.2.ne,hx'],he.trans ?_⟩
      linarith [mul_le_mul_of_nonneg_right h (sub_pos.mpr hm.2).le]
    have hn (z : ℝ) (hz : z ∈ Set.Ioo a b) : z ≠ t := fun h => hm (h ▸ hz)
    obtain ⟨z,hz,hz',he⟩ := ih hab hf (fun z hz hz' => hd z hz (by simp [hn _ hz,hz']))
    exact ⟨z,hz,by simp [hn _ hz,hz'],he⟩

theorem entropy_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt entropy (1+log x) x := by
  have h := (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx)
  convert h using 1
  · rfl
  field_simp
  ring

theorem kernel_cont (k : Mode) (x : ℝ) : Continuous (kernel k x) := by
  have hh : Continuous entropy := Real.continuous_mul_log
  unfold kernel
  fun_prop

def part (k : Mode) (m z : ℝ) := log |1-z/m| - k.sign * log (1+z/m)

def rate (k : Mode) (m z : ℝ) :=
  (1-k.sign)/2*(1+log (1/z)) + part k m z/2 -
    if m < z then G + log |1-z/m| else 0

private theorem kernel_deriv_lt (k : Mode) {x y : ℝ} (hy : 0 < y) (h : y < x) :
    HasDerivAt (kernel k x)
      ((-2*G-(1+log (x-y)) - k.sign*(1+log (x+y)) + 2*(1+log y))/4) y := by
  have h₁ := (entropy_deriv (sub_pos.mpr h).ne').comp y ((hasDerivAt_id' y).const_sub x)
  have h₂ := (entropy_deriv (by linarith : x+y ≠ 0)).comp y ((hasDerivAt_id' y).const_add x)
  have h₃ := ((((hasDerivAt_id' y).const_mul (-2*G)).add h₁).sub
    (h₂.const_mul k.sign)).add ((entropy_deriv hy.ne').const_mul 2)
  have ht := h₃.div_const 4
  apply (ht.congr_of_eventuallyEq (f₁:=kernel k x) ?_).congr_deriv
  · ring
  filter_upwards [gt_mem_nhds h] with z hz
  simp only [kernel,min_eq_right hz.le,abs_of_pos (sub_pos.mpr hz),Function.comp_apply,
    Pi.add_apply,Pi.sub_apply]

private theorem kernel_deriv_gt (k : Mode) {x y : ℝ} (hx : 0 < x) (h : x < y) :
    HasDerivAt (kernel k x)
      (((1+log (y-x)) - k.sign*(1+log (x+y)))/4) y := by
  have h₁ := (entropy_deriv (sub_pos.mpr h).ne').comp y ((hasDerivAt_id' y).sub_const x)
  have h₂ := (entropy_deriv (by linarith : x+y ≠ 0)).comp y ((hasDerivAt_id' y).const_add x)
  have h₃ := (((h₁.const_add (-2*G*x)).sub (h₂.const_mul k.sign)).add_const
    (2*entropy x)).div_const 4
  apply (h₃.congr_of_eventuallyEq (f₁:=kernel k x) ?_).congr_deriv
  · ring
  filter_upwards [lt_mem_nhds h] with z hz
  simp only [kernel,min_eq_left hz.le,abs_sub_comm x z,abs_of_pos (sub_pos.mpr hz),
    Function.comp_apply,Pi.sub_apply]

theorem kernel_deriv (k : Mode) {m z : ℝ} (hm : 0 < m) (hz : 0 < z) (hne : m ≠ z) :
    HasDerivAt (kernel k (1/m)) (rate k m z/2) (1/z) := by
  have h₁ : log (1/m+1/z) = log (1/z) + log (1+z/m) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1;field_simp;ring
  rcases lt_or_gt_of_ne hne with h|h
  · have h₂ : log (1/m-1/z) = log (1/z) + log |1-z/m| := by
      rw [abs_of_neg (sub_neg.mpr ((one_lt_div hm).mpr h)),neg_sub,
        ← log_mul (by positivity) (sub_pos.mpr ((one_lt_div hm).mpr h)).ne']
      congr 1;field_simp
    convert kernel_deriv_lt k (one_div_pos.mpr hz) (one_div_lt_one_div_of_lt hm h) using 1
    rw [rate,part,ite_eq_left h,h₁,h₂];ring
  have h₂ : log (1/z-1/m) = log (1/z) + log |1-z/m| := by
    rw [abs_of_pos (sub_pos.mpr ((div_lt_one hm).mpr h)),
      ← log_mul (by positivity) (sub_pos.mpr ((div_lt_one hm).mpr h)).ne']
    congr 1;field_simp
  convert kernel_deriv_gt k (one_div_pos.mpr hm) (one_div_lt_one_div_of_lt hz h) using 1
  rw [rate,part,ite_eq_right h.not_gt,h₁,h₂];ring

end ErdosWoods.Comparison.Orders.Null
