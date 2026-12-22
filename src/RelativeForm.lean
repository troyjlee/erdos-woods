import RelativeMotion
import RelativeEarlier
import SpectralBenchmark
import RelativeZero

/-!
# Evaluating the shifted form at an active slot

Write the normalized reading as a form in the two input coordinates.
At a measured initial slot the leading coefficient is a unit. The
transverse coefficient is divisible to depth e at a large prime.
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

def indexAt (i : ℕ) (b : Bool) : OAI.NumberTheory.Beal.Jets.Slot v.resPrime r.coeff :=
  (i,r.branch (extend v.embedding) b)

def form (i : ℕ) (b : Bool) (x : Slot) (a d : P.R) :=
  let j := r.indexAt v i b
  weighted (r.axisA v b x:ℂ_[v.resPrime]) (r.axisB v b x)
    (shift j T.x) (P.ev j a) (P.ev j d)

def earlier (s : Size) (i : ℕ) (a d : P.R) : Prop :=
  ∀ n < i, ∀ c, active s v.resPrime c n u = some ⟨power c,0⟩ →
    r.form v P T n c ⟨power c,0⟩ a d = 0

theorem unitRoot_power_sub (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (he : 0 < q.z.factorization v.resPrime.val) (k : ℕ) :
    VBound v.resPrime.val (r.unitRoot v ^ k - 1)
      (depth v.resPrime.val (q.z.factorization v.resPrime.val)) := by
  induction k with
  | zero => rw [pow_zero,sub_self]; exact VBound.zero
  | succ k ih =>
    have h := ih.mul (measured_root hq he (r.unitRoot_pow v)).bound
    rw [add_zero] at h
    apply (h.add (r.distance_bound v hq ht he)).congr
    ring

theorem first_contact (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (h5 : 5 ≤ v.resPrime.val) (he : 0 < q.z.factorization v.resPrime.val) (b : Bool) :
    VExact v.resPrime.val (r.axisA v b ⟨power b,0⟩) 0 ∧
      VBound v.resPrime.val (r.axisB v b ⟨power b,0⟩) (q.z.factorization v.resPrime.val) := by
  have hw : 0 < rate q v.resPrime.val := by rw [rate,effWeight_large h5]; exact_mod_cast he
  have h0 : (Slot.mk (power b) 0) ∈ Size.n8.slots := by cases b <;> decide
  have H := r.usable v h0 (b:=b) rfl
  rw [axisA,axisB,r.localFrame_pos v b hw,r.first_unit v hq he]
  apply H.initial_contact (by exact_mod_cast he)
  simpa [depth,twelve,show v.resPrime.val ≠ 2 by omega,show v.resPrime.val ≠ 3 by omega]
    using r.unitRoot_power_sub v hq ht he (power b)

theorem form_independent (hq : q.Primitive) (ht : |(q.value:ℝ)| < 1)
    (hx : active s v.resPrime b i u = some x) (a d : P.R) :
    let p := v.resPrime.val
    let h := rate q p
    let z := (p:ℝ)^i*u
    VBound p (r.form v P T i b x a d)
      (Local.saved p (q.z.factorization p) x + h*pivot x.i z) := by
  obtain ⟨hm,hb,_⟩ := active_some.mp hx
  let j := r.indexAt v i b
  have h := isolated (r.axis_saved v hq hm hb).1.coe (r.axisB_rate v hq ht hm hb).coe
    (T.higher j) (input_bound P j a) (input_bound P j d)
  refine h.mono (add_le_add le_rfl (pivot_one (rate_nonneg _ _) ?_))
  simp [Slot.order]

#print axioms first_contact
#print axioms form_independent
end ErdosWoods.Comparison.Orders.Radicals
