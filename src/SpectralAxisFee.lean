import SpectralReference
import SelectedNullGamma

/-!
# Return from the signed axis to the direct and reflected kernels
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open Real Finset Matrix Filter OAI.NumberTheory.Beal
open scoped Topology Matrix ComplexConjugate
open Trace
namespace Axis
variable {D : Type} {u : D → Bool} {B : D → Band} {i j : D}

open Radicals (directAt reflectAt)

def box (K : ℝ → ℝ → ℝ) (I J : Band) :=
  rect K I.hi⁻¹ I.lo⁻¹ J.hi⁻¹ J.lo⁻¹

def linear (I : Band) :=
  (I.lo⁻¹ * (log I.lo⁻¹ - eulerMascheroniConstant) -
    I.hi⁻¹ * (log I.hi⁻¹ - eulerMascheroniConstant)) / 2

def correction (I : Band) := linear I - I.width * log (2*π)/2

def base (x : ℝ) := (entropy x - G*x)/2

theorem correction_eq (I : Band) : correction I = base I.lo⁻¹ - base I.hi⁻¹ := by
  simp only [correction,linear,base,G,entropy,Band.width,one_div]
  ring

theorem cross_eq (u : D → Bool) (B : D → Band) (i j : D) :
    cross u B i j = if u i = u j then box (fun x y => entropy |x-y|) (B i) (B j)
      else -box (fun x y => entropy (x+y)) (B i) (B j) := by
  have hi := inv_pos.mpr (B i).hi_pos
  have hi' := inv_pos.mpr (B i).pos
  have hj := inv_pos.mpr (B j).hi_pos
  have hj' := inv_pos.mpr (B j).pos
  simp only [cross,left,right,Intervals.kernel,rect,box]
  cases u i <;> cases u j <;> simp only [ite_true,ite_false,Bool.false_eq_true,
    Bool.true_eq_false,sub_neg_eq_add,
    show ∀ x y : ℝ, -x-y = -(x+y) by intros; ring,abs_neg,
    abs_of_pos (add_pos hi hj),abs_of_pos (add_pos hi hj'),abs_of_pos (add_pos hi' hj),
    abs_of_pos (add_pos hi' hj')] <;> ring_nf

theorem inv_width (I : Band) : I.hi⁻¹ < I.lo⁻¹ := by
  simpa only [one_div] using one_div_lt_one_div_of_lt I.pos I.lt

theorem cut_le {I J : Band} (h : I.hi ≤ J.lo) : J.lo⁻¹ ≤ I.hi⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le I.hi_pos h

variable [DecidableEq D]

theorem min_part (h : Apart u B) (e : u i = u j) :
    box (fun x y => base (min x y)) (B i) (B j) = if i = j then correction (B i) else 0 := by
  have hi := inv_width (B i)
  have hj := inv_width (B j)
  by_cases hn : i = j
  · subst j
    simp [box,rect,correction_eq,min_eq_left hi.le,min_eq_right hi.le]
  rw [ite_eq_right hn]
  rcases h.either hn e with h₁|h₂
  · have he := cut_le h₁
    simp only [box,rect,min_eq_right he,min_eq_right (hj.le.trans he),
      min_eq_right (he.trans hi.le),min_eq_right ((hj.le.trans he).trans hi.le)]
    ring
  · have he := cut_le h₂
    simp only [box,rect,min_eq_left he,min_eq_left (hi.le.trans he),
      min_eq_left (he.trans hj.le),min_eq_left ((hi.le.trans he).trans hj.le)]
    ring

def pair (u : D → Bool) (B : D → Band) (i j : D) :=
  if u i = u j then box directAt (B i) (B j) else box reflectAt (B i) (B j)

theorem pair_eq (h : Apart u B) (i j : D) :
    pair u B i j = cross u B i j / 4 + if i = j then correction (B i) else 0 := by
  rw [pair,cross_eq]
  split
  next e =>
    rw [← min_part h e]
    simp only [box,rect,base,directAt]
    ring
  next e =>
    rw [ite_eq_right (show i ≠ j from fun he => e (congrArg u he))]
    simp only [box,rect,reflectAt]
    ring

#print axioms pair_eq
end Axis
end ErdosWoods.Comparison.Orders.Cascade
