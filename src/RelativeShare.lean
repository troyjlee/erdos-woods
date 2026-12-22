import RelativeStill

/-!
# The full first reading from earlier kernel equations

A positive-weight shifted band gains an extra unit by the higher
contact and the Frobenius condition on the input. The zero-weight
case uses the integral congruence. Selecting the earlier request in
the same packet gives exactly the credit in the explicit reading.
-/

set_option autoImplicit false
noncomputable section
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
  (P : Prism v.resPrime r.coeff) (T : ShiftAt q v.resPrime u)
  {a d : P.R}

theorem form_positive_share (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (hx : x ∈ s.slots) (hw : w ∈ x.shifts) (hp : w.p = v.resPrime.val)
    (he : 0 < q.z.factorization v.resPrime.val) (hg : x.order < w.q)
    (hb : x.k = power b) (hc : w.low = power c)
    (low : r.form v P T n c ⟨power c,0⟩ a d = 0) :
    VBound v.resPrime.val (r.form v P T (n+w.step) b x a d)
      (1 + rate q v.resPrime.val * pivot x.i ((v.resPrime.val:ℝ)^(n+w.step)*u)) := by
  have h := Shift.selected hx hw
  have h5 : 5 ≤ v.resPrime.val := hp ▸ h.1
  have hr : rate q v.resPrime.val = (q.z.factorization v.resPrime.val:ℝ) :=
    effWeight_large h5 _
  let z := ((v.resPrime.val:ℝ)^(n+w.step)*u)*rate q v.resPrime.val/6
  have hz : z / w.q / 2 = (v.resPrime.val:ℝ)^n*u*rate q v.resPrime.val/6/2 := by
    have hpos : 0 < (v.resPrime.val:ℝ) := by exact_mod_cast v.resPrime.property.pos
    unfold z
    rw [Shift.q,hp,Nat.cast_pow,pow_add]
    field_simp
  have hS := T.higher (r.indexAt v n c)
  change VExact _ _ ((v.resPrime.val:ℝ)^n*u*rate q v.resPrime.val/6/2) at hS
  rw [← hz] at hS
  obtain ⟨hL,hM⟩ := r.first_contact v hq ht h5 he c
  have hA := (r.axis_saved v hq hx hb).1
  rw [Local.saved,ite_eq_left (Or.inr h5)] at hA
  have hB := r.axisB_extra v hq ht hx hb hw hp he hg
  have hl := positive_weight r P (extend v.embedding) n h hp hb hc he hg a d z hL.coe
    hM.coe hS low hA.coe hB.coe (T.higher (r.indexAt v (n+w.step) b))
  exact hl.mono (add_le_add le_rfl (pivot_one (rate_nonneg _ _) (by simp [Slot.order,hr])))

theorem form_lower (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1) (j : Row)
    (hu : u < v.resPrime.val) (hx : active s v.resPrime b i u = some x)
    (lo : r.earlier v P T s i a d) :
    VBound v.resPrime.val (r.form v P T i b x a d)
      ((reading j q v).one x ((v.resPrime.val:ℝ)^i*u)) := by
  obtain ⟨hm,hb,_⟩ := active_some.mp hx
  rw [reading_one,shiftCredit]
  split
  next hw =>
    obtain ⟨w,hw,hp,hg⟩ := hw
    have h := Shift.selected hm hw
    have h5 : 5 ≤ v.resPrime.val := hp.symm ▸ h.1
    obtain ⟨c,n,hc,rfl,hn,hl⟩ := active_shift hu hx hw hp.symm
    have hlow := lo n hn c hl
    rw [Local.saved,ite_eq_left (Or.inr h5),zero_add,add_comm _ 1]
    by_cases he : q.z.factorization v.resPrime.val = 0
    · have hz : rate q v.resPrime.val = 0 := by rw [rate,he,effWeight_zero]
      rw [hz,zero_mul,add_zero]
      exact r.form_zero_share v P T hq hz h hp.symm hb hc hlow
    exact r.form_positive_share v P T hq ht hm hw hp.symm (Nat.pos_of_ne_zero he)
      (hg.resolve_left he) hb hc hlow
  rw [add_zero,add_comm]
  exact r.form_independent v P T hq ht hx a d

#print axioms form_lower
end ErdosWoods.Comparison.Orders.Radicals
