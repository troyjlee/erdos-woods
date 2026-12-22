import RelativeOffset

/-!
# The first row in the displaced basis

Read a pair of algebraic coefficients with one common multiplier and
zero first coefficients in the dual numbers. The diagonal is fixed at
the base frequency, so every higher slot sees the correct power of the
same shift. The scalar left over from symmetrizing the two shifts is
recorded explicitly.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField Matrix OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Descent
open ErdosWoods.Comparison.Orders.Symmetric
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}

structure Realized (U : Dual P) (i : Slot p K) (M : Pairing P.R)
    (l : ℂ_[p]) (A B : PadicAlgCl p) : Prop where
  left : U.ev2 i (M 0 0) = ⟨l*(A:ℂ_[p]),0⟩
  right : U.ev2 i (M 0 1) = ⟨l*(B:ℂ_[p]),0⟩

def displace (P : Prism p K) (M : Pairing P.R) (x : ℂ_[p]) : Pairing P.R :=
  M * Matrix.diagonal (bracket P x)

def shift (i : Slot p K) (x : ℂ_[p]) : ℂ_[p] := x^(p.val^i.1)
def qval (i : Slot p K) (q : ℝ) : ℝ := (p.val:ℝ)^i.1*q

variable {U : Dual P} {i : Slot p K} {M : Pairing P.R} {x l : ℂ_[p]}
  {A B : PadicAlgCl p} {t r' c d δ : ℝ}

omit [NumberField K] in
theorem shift_exact (i : Slot p K) (hx : VExact p.val x t) :
    VExact p.val (shift i x) (qval i t) := by
  simpa only [shift,qval,Nat.cast_pow] using hx.pow (p.val^i.1)

theorem det_shift (hd : VExact p.val (P.ev i M.det) (2*r'))
    (hx : VExact p.val x t) (ht : 0 ≤ t) :
    VExact p.val (P.ev i (displace P M x).det) (2*(r'+qval i t)) := by
  rw [displace,Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_two,map_mul,map_mul,
    bracket_ev i (norm_le hx ht),show bracket P x 1 = 1 from rfl,map_one,mul_one,mul_add]
  have h2 := (shift_exact i hx).pow 2
  rw [Nat.cast_ofNat] at h2
  exact hd.mul h2

namespace Realized
variable (h : Realized U i M l A B)
include h

theorem left_value (hx : ‖x‖ ≤ 1) :
    P.ev i (displace P M x 0 0) = l*A*(shift i x)^2 := by
  rw [displace,Matrix.mul_diagonal,map_mul,ev_const U i h.left,bracket_ev i hx]
  rfl

theorem right_value (x : ℂ_[p]) : P.ev i (displace P M x 0 1) = l*B := by
  rw [displace,Matrix.mul_diagonal,show bracket P x 1 = 1 from rfl,mul_one]
  exact ev_const U i h.right

theorem equation (hx : ‖x‖ ≤ 1) (hn : x ≠ 0) (a d : P.R) :
    P.ev i (output (displace P M x) a d) = (l*shift i x) *
      weighted (A:ℂ_[p]) B (shift i x) (P.ev i a) (P.ev i d) := by
  rw [output,map_add,map_mul,map_mul,h.left_value hx,h.right_value,weighted]
  have hi : shift i x ≠ 0 := pow_ne_zero _ hn
  field_simp

theorem kernel (hx : ‖x‖ ≤ 1) (hn : x ≠ 0) (hl : l ≠ 0) {a d : P.R}
    (he : P.ev i (output (displace P M x) a d) = 0) :
    weighted (A:ℂ_[p]) B (shift i x) (P.ev i a) (P.ev i d) = 0 := by
  rw [h.equation hx hn] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hl (pow_ne_zero _ hn))

theorem left_jet (hx : VExact p.val x t) (ht : 0 ≤ t)
    {r : ℝ} (hl : VExact p.val l r) (hz : VExact p.val (P.ev i (P.coeta i)) δ)
    (ha : JBound A c d) (le : d ≤ c) (hle : δ+d ≤ c) :
    VBound p.val (adjusted U i (offset P i l) (displace P M x 0 0))
      (r + (δ+d) + 2*qval i t) := by
  have hy := bracket_clean U i hx ht
  have hp := hl.bound.mul ha.val.coe
  rw [← ev_const U i h.left] at hp
  rw [displace,Matrix.mul_diagonal]
  have hd := adjusted_lift U i hl hz ha le h.left
  have hm := adjusted_mul U i (offset P i l) hp hy.val.bound hd hy.der (m:=r + (δ+d) + 2*qval i t)
  have hfull : VBound p.val (adjusted U i (offset P i l) (M 0 0 * bracket P x 0))
      (r + (δ+d) + 2*qval i t) := by
    apply hm <;> unfold qval <;> linarith
  exact hfull

theorem right_jet (x : ℂ_[p]) {r : ℝ} (hl : VExact p.val l r)
    (hz : VExact p.val (P.ev i (P.coeta i)) δ)
    (hb : JBound B c d) (le : d ≤ c) :
    VBound p.val (adjusted U i (offset P i l) (displace P M x 0 1))
      (r + (δ+d)) := by
  rw [displace,Matrix.mul_diagonal,show bracket P x 1 = 1 from rfl,mul_one]
  exact adjusted_lift U i hl hz hb le h.right

end Realized
#print axioms Realized.equation
end ErdosWoods.Comparison.Orders.Relative
