import RelativePacket

/-!
# The joint two-occurrence reading

Use the true transverse depth to price the first copy of a double
request. Its second copy carries the difference between the published
two-layer floor and that intermediate value. This works even when
the intermediate value exceeds the one-layer reference pivot.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open NumberField OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative

def middle (q : Ratio) (p : ℕ) (z : ℝ) :=
  if 0 < rate q p then base (depth p (q.z.factorization p)) (z*rate q p/6/2) else 0

theorem middle_pos {q : Ratio} {p : ℕ} (hw : 0 < rate q p) (z : ℝ) :
    middle q p z = base (depth p (q.z.factorization p)) (z*rate q p/6/2) :=
  ite_eq_left hw

theorem middle_zero {q : Ratio} {p : ℕ} (hw : rate q p = 0) (z : ℝ) :
    middle q p z = 0 := ite_eq_right (not_lt.mpr hw.le)

theorem remainder_le {q : Ratio} {p : ℕ} [Fact p.Prime]
    (hw : 0 < rate q p) (z b : ℝ) :
    min (2*rate q p*pivot 0 z) b - middle q p z ≤
      Relative.next (depth p (q.z.factorization p)) (z*rate q p/6/2) b := by
  rw [middle_pos hw,sub_le_iff_le_add',combined]
  apply min_le_min_right
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pivot_one hw.le (by simpa only [Nat.cast_zero,mul_zero,zero_add,one_mul,rate]
      using (positive_depth hw).2.2.1)) (by norm_num)

end ErdosWoods.Comparison.Orders.Local

namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)
open Local Haar
variable {s : Size} {u : ℝ} {x : Slot} {b c : Bool} {i n : ℕ} {w : Shift}
  (D : Descent.DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt q v.resPrime u)

open ErdosWoods.Comparison.Orders.Symmetric (Pairing)

theorem form_middle (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1) (j : Row) (i : ℕ) (a d : D.P.R) :
    VBound v.resPrime.val (r.form v D.P T i false Size.mainSlot a d)
      (middle q v.resPrime.val ((v.resPrime.val:ℝ)^i*u)) := by
  let k := r.indexAt v i false
  have h := T.higher k
  rcases (rate_nonneg q v.resPrime.val).eq_or_lt with hz|hw
  · have ha := r.axis_saved v hq (Size.main_mem .n8) (b:=false) rfl
    dsimp only at ha
    rw [saved_main] at ha
    have h₀ := first_bound ha.1.coe ha.2.coe h (input_bound D.P k a) (input_bound D.P k d)
    rw [middle_zero hz.symm]
    simp only [← hz,mul_zero,zero_div,zero_add,sub_zero,min_self] at h₀
    exact h₀
  obtain ⟨ha,hb,_⟩ := r.first_jet v D.P hq ht hw j
  have h₀ := first_bound ha.val.coe hb.val.bound.coe h (input_bound D.P k a) (input_bound D.P k d)
  rw [zero_add,add_zero] at h₀
  rw [middle_pos hw]
  exact h₀

variable {y : ℕ} {j : Row} (R : Radicals (Row.ratio y j).value E)
  (A : DualPair v.resPrime R.coeff.val.toRingHom)
  (S : ShiftAt (Row.ratio y j) v.resPrime u)

theorem form_divided (hy : 0 < y) (ht : |((Row.ratio y j).value:ℝ)| < 1)
    (i : ℕ) {M : Pairing A.P.R} {l : ℂ_[v.resPrime]} {z : ℝ}
    (hr : Realized A.U (R.indexAt v i false) M l (R.axisA v false Size.mainSlot)
      (R.axisB v false Size.mainSlot))
    (hl : VExact v.resPrime.val l z) {a d w : A.P.R}
    (he : output (displace A.P M S.x) a d = A.P.eta (R.indexAt v i false) * w) :
    let q := Row.ratio y j
    let k := R.indexAt v i false
    let f := (v.resPrime.val:ℝ)^i*u
    VBound v.resPrime.val (A.P.ev k w)
      (z + qval k (motion q v.resPrime u) + ((reading j q v).two f - middle q v.resPrime.val f)) := by
  let q := Row.ratio y j
  have hz := R.coeta_exact A.P (R.indexAt v i false)
  dsimp only
  rcases (rate_nonneg q v.resPrime.val).eq_or_lt with h0|hw
  · obtain ⟨ha,hb⟩ := R.zero_jet v hy h0.symm
    have hval := S.val
    have ht₀ : motion q v.resPrime u = 0 := by rw [motion,← h0,mul_zero,zero_div,zero_div]
    rw [ht₀] at hval
    rw [ht₀,reading_still _ _ _ h0.symm,middle_zero h0.symm,sub_zero,qval,mul_zero,add_zero]
    exact hr.second_zero hval hl hz (delta_range _).1 ha hb he
  obtain ⟨ha,hb,hc⟩ := R.first_jet v A.P (Row.primitive hy j) ht hw j
  have hd := hr.second_positive S.val S.pos hl hz (delta_range _).1 ha hb hc he
  refine hd.mono (add_le_add le_rfl ?_)
  rw [motion_scaled,reading_two]
  exact remainder_le hw _ _

#print axioms form_middle
#print axioms form_divided
end ErdosWoods.Comparison.Orders.Radicals
