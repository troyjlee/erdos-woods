import LocalOriented

/-!
# Common divisibility and contact of the actual coefficient pair

The longitudinal coordinate contains the common extraction. The
transverse coordinate also contains the Padé remainder, multiplied
by units from the basis and the nearest twelfth root.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric
open Selected Relative Descent
variable {q : Ratio} {E : Type} [Field E] [NumberField E] (r : Radicals q.value E)
  (v : FinPlace E)

open Local
variable {s : Size} {x : Slot} {b : Bool}

theorem localU_integral (hq : q.Primitive) :
    VBound v.resPrime.val (r.localU v) 0 :=
  (oriented_root hq (r.localU_pow v)).bound.mono (by positivity)

theorem embedded_saved (hq : q.Primitive) (hx : x ∈ s.slots) :
    ∀ j, VBound v.resPrime.val (r.embedded v x j)
      (Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x) := by
  let d := Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x
  have hu := r.localU_integral v hq
  have ht : VBound v.resPrime.val (x.direct (r.localU v ^ 12)) d ∧
      VBound v.resPrime.val (x.reversed (r.localU v ^ 12)) d := by
    by_cases he : 0 < q.z.factorization v.resPrime.val
    · rw [r.measured_U v hq he,← map_pow,r.root,map_ratCast]
      exact common_measured hx hq he
    rw [show d = 0 by simp [d,Local.saved,Nat.eq_zero_of_not_pos he]]
    exact mark_integral x (by simpa using hu.pow 12)
  have h₁ := (hu.pow x.k).mul ht.1
  rw [mul_zero,zero_add] at h₁
  have hz := (r.localZ_jet v).val.pow x.k
  rw [mul_zero] at hz
  rw [r.embedded_eq]
  intro j
  fin_cases j
  · exact h₁.add ht.2
  have l := h₁.mul hz.bound
  have g := ht.2.mul hz.inv.bound
  rw [add_zero] at l
  rw [neg_zero,add_zero] at g
  exact l.add g

theorem axis_saved (hq : q.Primitive) (hx : x ∈ s.slots) (hb : x.k = power b) :
    let d := Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x
    VBound v.resPrime.val (r.axisA v b x) d ∧ VBound v.resPrime.val (r.axisB v b x) d := by
  have hw := r.embedded_saved v hq hx
  unfold axisA axisB
  rcases (rate_nonneg q v.resPrime.val).eq_or_lt with hz|hp
  · rw [r.localFrame_zero v b hz.symm,FlagBasis.along_identity,FlagBasis.across_identity]
    exact ⟨hw 0,hw 1⟩
  rw [r.localFrame_pos v b hp]
  have H := (r.usable v hx hb).integral
  have m {a : PadicAlgCl v.resPrime} (j : Fin 2) (ha : JBound a 0 (-delta v.resPrime.val)) :
      VBound v.resPrime.val (r.embedded v x j * a)
        (Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x) := by
    simpa only [add_zero] using (hw j).mul ha.val
  exact ⟨(m 0 H.d).sub (m 1 H.c),(m 1 H.a).sub (m 0 H.b)⟩

theorem axisB_contact (hq : q.Primitive) (hw : 0 < rate q v.resPrime.val)
    (hx : x ∈ s.slots) (hb : x.k = power b)
    {d : ℝ} (hc : VBound v.resPrime.val (x.residue (r.unitRoot v)) d) :
    VBound v.resPrime.val (r.axisB v b x) d := by
  have H := r.usable v hx hb
  rw [axisB,r.localFrame_pos v b hw,r.embedded_unit v hq (rate_measured hw),
    H.fits.across_split]
  have h := (H.unity.val.bound.mul hc).mul H.multiplier.val
  rw [zero_add,add_zero] at h
  apply h.congr
  unfold Slot.residue
  ring

theorem axisB_rate (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (hx : x ∈ s.slots) (hb : x.k = power b) :
    VBound v.resPrime.val (r.axisB v b x)
      (Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x +
       x.order * rate q v.resPrime.val) := by
  rcases (rate_nonneg q v.resPrime.val).eq_or_lt with hz|hw
  · rw [← hz,mul_zero,add_zero]
    exact (r.axis_saved v hq hx hb).2
  have he := rate_measured hw
  exact r.axisB_contact v hq hw hx hb
    (after_extraction hx hw (measured_root hq he (r.unitRoot_pow v)).bound
      (r.distance_bound v hq ht he))

theorem axisB_extra (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (hx : x ∈ s.slots) (hb : x.k = power b)
    {w : Shift} (hw : w ∈ x.shifts) (hp : w.p = v.resPrime.val)
    (he : 0 < q.z.factorization v.resPrime.val) (hg : x.order < w.q) :
    VBound v.resPrime.val (r.axisB v b x)
      (x.order * (q.z.factorization v.resPrime.val:ℝ) + 1) := by
  have h5 := (Shift.selected hx hw).1
  rw [hp] at h5
  have hpos : 0 < rate q v.resPrime.val := by rw [rate,effWeight_large h5]; exact_mod_cast he
  apply r.axisB_contact v hq hpos hx hb
  apply high_extra hx hw hp he hg (measured_root hq he (r.unitRoot_pow v)).bound
  simpa [depth,twelve,show v.resPrime.val ≠ 2 by omega,show v.resPrime.val ≠ 3 by omega]
    using r.distance_bound v hq ht he

#print axioms axisB_rate
#print axioms axisB_extra
end ErdosWoods.Comparison.Orders.Radicals
