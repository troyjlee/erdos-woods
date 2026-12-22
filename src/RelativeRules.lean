import RelativeError
import RelativeHistory

/-!
# Arithmetic of the relative first coefficient

The errors in the sum and product rules have the valuation of the
inputs, with an extra factor of the complementary parameter. They
remain harmless when a slot has negative second-layer contribution.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open TrivSqZeroExt
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  (U : Descent.Dual P) (i : Slot p K) {x y : P.R} {a b c d : ℝ}

theorem correction_add (hx : VBound p.val (P.ev i x) a)
    (hy : VBound p.val (P.ev i y) a) :
    VBound p.val (correction U i (x+y) - correction U i x - correction U i y) a := by
  have hd : VBound p.val (P.D (P.ev i x + P.ev i y) - P.D (P.ev i x) - P.D (P.ev i y)) a :=
    (P.D_add _ _).trans (max_le hx hy)
  have h := (input_bound P i (P.coeta i)).mul hd
  rw [zero_add] at h
  simp only [correction,map_add,snd_add]
  apply h.congr
  ring

theorem correction_mul (hx : VBound p.val (P.ev i x) a)
    (hy : VBound p.val (P.ev i y) b) :
    VBound p.val (correction U i (x*y) - P.ev i x * correction U i y -
      P.ev i y * correction U i x) (a+b) := by
  have h := (input_bound P i (P.coeta i)).mul
    ((hx.mul hy).of_norm_le (by rw [norm_mul]; exact P.D_mul _ _ :
      ‖P.D (P.ev i x * P.ev i y) - P.ev i x * P.D (P.ev i y) - P.ev i y * P.D (P.ev i x)‖ ≤
        ‖P.ev i x * P.ev i y‖))
  rw [zero_add] at h
  simp only [correction,map_mul,DualNumber.snd_mul,U.fst_dualEv]
  apply h.congr
  ring

theorem add_bound (hx : VBound p.val (P.ev i x) a) (hy : VBound p.val (P.ev i y) a)
    (dx : VBound p.val (correction U i x) c) (dy : VBound p.val (correction U i y) c)
    (le : c ≤ a) : VBound p.val (correction U i (x+y)) c := by
  have h := (((correction_add U i hx hy).mono le).add dy).add dx
  rwa [sub_add_cancel,sub_add_cancel] at h

theorem mul_bound (hx : VBound p.val (P.ev i x) a) (hy : VBound p.val (P.ev i y) b)
    (dx : VBound p.val (correction U i x) c) (dy : VBound p.val (correction U i y) d)
    {m : ℝ} (h₀ : m ≤ a+b) (h₁ : m ≤ a+d) (h₂ : m ≤ b+c) :
    VBound p.val (correction U i (x*y)) m := by
  have h := (((correction_mul U i hx hy).mono h₀).add ((hy.mul dx).mono h₂)).add
    ((hx.mul dy).mono h₁)
  rwa [sub_add_cancel,sub_add_cancel] at h

theorem input_product (h : VBound p.val (P.ev i x) a)
    (dx : VBound p.val (correction U i x) c) (hy : VBound p.val (P.ev i y) b)
    {m : ℝ} (le : m ≤ a) (lt : m ≤ b+c) :
    VBound p.val (correction U i (x*y)) m := by
  have h' := integral_correction U i y
  have hm := correction_mul U i h (input_bound P i y)
  rw [add_zero] at hm
  have hh := h.mul h'
  rw [add_zero] at hh
  have r := ((hm.mono le).add ((hy.mul dx).mono lt)).add (hh.mono le)
  rwa [sub_add_cancel,sub_add_cancel] at r

theorem quotient_bound {A B a d y : P.R} {m f g l : ℝ}
    (hA : VBound p.val (P.ev i A) f) (hB : VBound p.val (P.ev i B) f)
    (dA : VBound p.val (correction U i A) f) (dB : VBound p.val (correction U i B) g)
    (hd : VBound p.val (P.ev i d) l) (hm : m ≤ f) (hg : m ≤ l+g)
    (he : A*a + B*d = P.eta i * y) : VBound p.val (P.ev i y) m := by
  rw [← on_kernel U i _ _ he]
  have ha := input_bound P i a
  have hd' := input_bound P i d
  have ha₁ := hA.mul ha
  have hd₁ := hB.mul hd'
  rw [add_zero,← map_mul] at ha₁ hd₁
  exact add_bound U i ha₁ hd₁ (input_product U i hA dA ha hm (by simpa using hm))
    (input_product U i hB dB hd hm hg) hm

#print axioms quotient_bound
end ErdosWoods.Comparison.Orders.Relative
