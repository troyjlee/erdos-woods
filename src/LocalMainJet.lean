import LocalDivisibility
import LocalMeasuredZero

/-!
# The two derivative bounds for the main slot

At positive weight the transverse coordinate has exact valuation c.
At zero weight it is enough for both derivatives to meet the truncated
floor. This includes poles and both exceptional primes.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
namespace Local
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric
open Selected Relative Descent

def floorAt (j : Row) (p : ℕ) (a : Site) : ℝ :=
  if a.1 = 0 then unmeasuredFloor j p a.2 else measuredFloor p a.1

theorem row_zero {p : ℕ} [Fact p.Prime] {u z : PadicAlgCl p} {b : ℝ}
    (hu : JBound u 0 (min 0 b - delta p)) (hz : JExact z 0 (-delta p)) :
    JBound (row z u 1 0) 0 (min 0 b - delta p) ∧
      JBound (row z u 1 1) 0 (min 0 b - delta p) := by
  have hm : min 0 b - delta p ≤ -delta p := by linarith [min_le_left (0:ℝ) b]
  have h : JBound (1:PadicAlgCl p) 0 (min 0 b - delta p) :=
    JExact.one.bound.mono le_rfl (hm.trans (neg_nonpos.mpr (delta_range p).1))
  have hi : JBound z⁻¹ 0 (min 0 b - delta p) := by
    simpa using (hz.mono (show min 0 b - delta p ≤ -delta p from hm)).inv.bound
  have h₁ : JBound (u*z) 0 (min 0 b - delta p) := by simpa using hu.mul (hz.mono hm).bound
  have h₂ : JBound (1*z⁻¹) 0 (min 0 b - delta p) := by simpa using hi
  exact ⟨hu.add h,h₁.add h₂⟩

end Local
namespace Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Local Selected
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)

theorem first_jet (P : Prism v.resPrime r.coeff)
    (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1) (hw : 0 < rate q v.resPrime.val)
    (j : Row) :
    let p := v.resPrime.val
    let c := depth p (q.z.factorization p)
    let b := floorAt j p (q.exponents p)
    JBound (r.axisA v false Size.mainSlot) 0 (-delta p) ∧
      JExact (r.axisB v false Size.mainSlot) c (b-delta p) ∧ b ≤ c := by
  have hu := r.principal_unit v P hq ht hw
  have hc := depth_one hw
  have he := rate_measured hw
  have h := r.usable v (Size.main_mem .n8) (b:=false) rfl
  have ha := h.initial_along hc hu
  have hb := h.initial_across hu
  have hf := (positive_depth hw).2.2.2
  have hm := (delta_range v.resPrime.val).2
  have hi : r.embedded v Size.mainSlot =
      row (v.embedding r.z ^ Size.mainSlot.k)
        (r.unitRoot v * v.embedding (r.nearest v) ^ Size.mainSlot.k) 1 := by
    simpa only [Size.mainSlot,power,Bool.false_eq_true,↓reduceIte,pow_one] using r.first_unit v hq he false
  dsimp only [axisA,axisB,floorAt,Ratio.exponents]
  rw [r.localFrame_pos v false hw,hi,ite_eq_right he.ne']
  exact ⟨ha.bound,hb.mono (by linarith),by linarith⟩

variable {y : ℕ} {j : Row} (R : Radicals (Row.ratio y j).value E)

theorem zero_root (hy : 0 < y) (hw : rate (Row.ratio y j) v.resPrime.val = 0) :
    let p := v.resPrime.val
    let b := floorAt j p ((Row.ratio y j).exponents p)
    JBound (R.localU v) 0 (min 0 b - delta p) := by
  dsimp only [floorAt]
  split
  next he =>
    exact (unmeasured hy he (R.localU_pow v)).bound.mono (by positivity)
      (sub_le_sub (min_le_right ..) le_rfl)
  next he =>
    have hm : 0 < (Row.ratio y j).z.factorization v.resPrime.val := Nat.pos_of_ne_zero he
    have hu := R.localU_pow v
    rw [orient,ite_eq_right (denominator_unit (Row.primitive hy j) v.resPrime.property hm)] at hu
    exact (measured_zero (Row.primitive hy j) hm hw hu).bound.mono le_rfl
      (sub_le_sub (min_le_right ..) le_rfl)

theorem zero_jet (hy : 0 < y) (hw : rate (Row.ratio y j) v.resPrime.val = 0) :
    let p := v.resPrime.val
    let b := floorAt j p ((Row.ratio y j).exponents p)
    JBound (R.axisA v false Size.mainSlot) 0 (min 0 b - delta p) ∧
      JBound (R.axisB v false Size.mainSlot) 0 (min 0 b - delta p) := by
  have hi : R.embedded v Size.mainSlot = row (R.localZ v) (R.localU v) 1 := by
    simpa [power,Size.mainSlot] using R.embedded_first v false
  dsimp only [axisA,axisB]
  rw [R.localFrame_zero v false hw,hi,FlagBasis.along_identity,FlagBasis.across_identity]
  exact row_zero (R.zero_root v hy hw) (R.localZ_jet v)

#print axioms first_jet
#print axioms zero_jet
end Radicals
end ErdosWoods.Comparison.Orders
