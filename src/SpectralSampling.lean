import SpectralCoefficients

/-!
# A common refinement for the trace, flags and actual readings

The sample average for the linear contribution converges to its
logarithmic integral. We bound its variation on each panel by the
mesh times a fixed finite constant independent of the refinement.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

variable {H N : ℕ}

open OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

def bound (f : A.Piece → ℝ) := ∑ I, |f I|

theorem step_bound (f : A.Piece → ℝ) (z : ℝ) : |A.step f z| ≤ A.bound f := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => ?_)
  split
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem ordinary_bound (f : A.Piece → ℝ) (p : Nat.Primes) (u : ℝ) :
    |A.ordinary f p u| ≤ A.last * A.bound f := by
  have h := (abs_sum_le_sum_abs (fun i => A.step f ((p.val:ℝ)^i*u)) (range A.last)).trans
    (sum_le_sum (fun i _ => A.step_bound f ((p.val:ℝ)^i*u)))
  rwa [sum_const,card_range,nsmul_eq_mul] at h

variable {E : Type} [Field E] [NumberField E] (q : Ratio) (v : FinPlace E)

def frequencies (m : ℕ) :=
  cuts s v.resPrime (sampleCuts v.resPrime (A.panelCuts v.resPrime) (Haar.step q v (tol m)))

def refineAt (m : ℕ) : Division (base v.resPrime) (A.frequencies q v m) :=
  refining s q v (A.panelCuts v.resPrime) m

theorem refine_subset (m : ℕ) : A.panelCuts v.resPrime ⊆ A.frequencies q v m :=
  (extra_subset _ _ _).trans subset_union_left

theorem refine_ratio (m : ℕ) {I : Band} (hI : I ∈ (A.refineAt q v m).parts) :
    (sample I:ℝ)/I.lo ≤ 1 + tol m :=
  refining_ratio s q v _ m hI

theorem ordinary_error (f : A.Piece → ℝ) (m : ℕ) :
    |(A.refineAt q v m).estimate (fun u => A.ordinary f v.resPrime u * u) - A.logarithmic f| ≤
      (base v.resPrime).width * (A.last * A.bound f * tol m) := by
  let Y := A.refineAt q v m
  apply Y.estimate_error (A.ordinary_total f v.resPrime)
  intro I hI x hx
  have hs := sample_mem I
  have he : A.ordinary f v.resPrime (sample I) = A.ordinary f v.resPrime x := by
    exact sum_congr rfl fun i _ => A.step_const (Y.clean I hI) (A.refine_subset q v m)
      hs hx (Y.under _ hI hs).1 (Y.under _ hI hx).1 _ i
  have hu := sampled_fine s v.resPrime (A.panelCuts v.resPrime) (step_pos q v (tol_pos m))
    I hI _ hs _ hx
  rw [he,← mul_sub,abs_mul]
  exact mul_le_mul (A.ordinary_bound f v.resPrime x) (hu.trans (step_le q v (tol_pos m).le))
    (abs_nonneg _) ((abs_nonneg _).trans (A.ordinary_bound f v.resPrime x))

theorem ordinary_limit (f : A.Piece → ℝ) :
    Tendsto (fun m => (A.refineAt q v m).estimate (fun u => A.ordinary f v.resPrime u * u))
      atTop (𝓝 (A.logarithmic f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh := (tol_limit.const_mul (A.last * A.bound f)).const_mul (base v.resPrime).width
  rw [mul_zero,mul_zero] at hh
  simp only [Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (A.ordinary_error q v f) hh

#print axioms ordinary_limit
end ErdosWoods.Comparison.Orders.Discount.Layout
