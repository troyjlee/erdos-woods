import RelativeDisplace

/-!
# The first divided row after a shared diagonal shift

Suppose the output of the row is η times y. A transverse valuation c
gives the second input an extra q−min(q,c−q) units of divisibility.
Use this in the derivative estimate after removing the multiplier.
The case of zero weight needs no information about that input.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Descent
open ErdosWoods.Comparison.Orders.Symmetric
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {U : Dual P} {i : Slot p K} {M : Pairing P.R} {x l : ℂ_[p]}
  {A B : PadicAlgCl p} {t r b c δ : ℝ} {a d y : P.R}

namespace Realized
variable (h : Realized U i M l A B)
include h

theorem second_bound (hx : VExact p.val x t) (ht : 0 ≤ t) (hl : VExact p.val l r)
    (hz : VExact p.val (P.ev i (P.coeta i)) δ) (hδ : 0 ≤ δ)
    {g k m : ℝ} (hA : JBound A 0 (g-δ)) (hB : JBound B c (b-δ))
    (hg : g ≤ 0) (hb : b ≤ c)
    (hd : VBound p.val (P.ev i d) k) (hk : 0 ≤ k)
    (h₀ : m ≤ qval i t) (h₁ : m ≤ c-qval i t)
    (h₂ : m ≤ qval i t+g) (h₃ : m ≤ k+b-qval i t)
    (he : output (displace P M x) a d = P.eta i * y) :
    VBound p.val (P.ev i y) (r+qval i t+m) := by
  have dt := (shift_exact i hx).pow 2
  rw [Nat.cast_ofNat] at dt
  have ha : VBound p.val (P.ev i (displace P M x 0 0)) (r+qval i t+m) := by
    rw [h.left_value (norm_le hx ht)]
    exact ((hl.bound.mul hA.val.coe).mul dt.bound).mono (by linarith)
  have hr : VBound p.val (P.ev i (displace P M x 0 1)) (r+qval i t+m) := by
    rw [h.right_value]
    exact (hl.bound.mul hB.val.coe).mono (by linarith)
  have da := h.left_jet hx ht hl hz hA (by linarith) (by linarith)
  have dr := h.right_jet x hl hz hB (by linarith)
  exact adjusted_quotient U i _ ha hr da dr (input_bound P i a) hd hk
    le_rfl (by linarith) (by linarith) he

theorem second_positive (hx : VExact p.val x t) (ht : 0 ≤ t) (hl : VExact p.val l r)
    (hz : VExact p.val (P.ev i (P.coeta i)) δ) (hδ : 0 ≤ δ)
    (hA : JBound A 0 (-δ)) (hB : JExact B c (b-δ)) (hb : b ≤ c)
    (he : output (displace P M x) a d = P.eta i * y) :
    VBound p.val (P.ev i y) (r+qval i t+next c (qval i t) b) := by
  have hker := h.kernel (norm_le hx ht) hx.ne hl.ne
    (a:=a) (d:=d) (by rw [he,map_mul,ev_eta,zero_mul])
  have hd := transverse hA.val.coe hB.val.coe (shift_exact i hx) (input_bound P i a)
    (input_bound P i d) hker
  have hf : base c (qval i t) ≤ qval i t := min_le_left ..
  have hn : next c (qval i t) b ≤ base c (qval i t) := min_le_left ..
  have hm : next c (qval i t) b ≤ b-base c (qval i t) := min_le_right ..
  exact h.second_bound hx ht hl hz hδ (g:=0) (by simpa using hA) hB.bound le_rfl hb
    hd (sub_nonneg.mpr hf) (hn.trans hf) (hn.trans (min_le_right ..))
    (by linarith) (by linarith) he

theorem second_zero (hx : VExact p.val x 0) (hl : VExact p.val l r)
    (hz : VExact p.val (P.ev i (P.coeta i)) δ) (hδ : 0 ≤ δ)
    (hA : JBound A 0 (min 0 b-δ)) (hB : JBound B 0 (min 0 b-δ))
    (he : output (displace P M x) a d = P.eta i * y) :
    VBound p.val (P.ev i y) (r+min 0 b) := by
  have h0 := min_le_left (0:ℝ) b
  have hq : qval i 0 = 0 := by simp [qval]
  simpa only [hq,add_zero] using h.second_bound hx le_rfl hl hz hδ hA hB h0 h0
    (input_bound P i d) le_rfl (m:=min 0 b) (by linarith) (by linarith)
    (by linarith) (by linarith) he

end Realized
#print axioms Realized.second_positive
#print axioms Realized.second_zero
end ErdosWoods.Comparison.Orders.Relative
