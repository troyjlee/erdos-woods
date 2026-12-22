import SelectedBillSpan

/-!
# The diagonal and the two off-diagonal signs on a full interval
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Charges
open Trace Haar


open ErdosWoods.Comparison.Four.Spectral.Infinity
variable {I J : Segment}

def same (u : ℝ) (I J : Segment) : ℝ := if I.index=J.index then u else -1
def pairFee (u : ℝ) (I J : Segment) :=
  (I.order:ℝ)*J.order * (same u I J * hull directAt I J - hull reflectAt I J)

theorem reflected (I J : Segment) :
    hull reflectAt I J = -reflectedVia I J Infinity.four /4 := by
  simp only [hull,rect,reflectAt,entropy,reflectedVia,Infinity.four,Infinity.F,Rat.cast_add]
  ring

theorem pair_comm (u : ℝ) (I J : Segment) : pairFee u I J = pairFee u J I := by
  have hd (x y : ℝ) : directAt x y = directAt y x := by
    rw [directAt,directAt,min_comm,abs_sub_comm]
  have hr (x y : ℝ) : reflectAt x y = reflectAt y x := by
    rw [reflectAt,reflectAt,add_comm]
  unfold pairFee same hull rect
  simp only [@eq_comm _ I.index J.index]
  rw [hd I.r J.r,hd I.r J.l,hd I.l J.r,hd I.l J.l,
    hr I.r J.r,hr I.r J.l,hr I.l J.r,hr I.l J.l]
  ring

theorem diagonal (hi : I.Good s) :
    (I.order:ℝ) * I.order * hull directAt I I = 2 * Infinity.diagonal I := by
  have hl : (I.l:ℝ) < I.r := by exact_mod_cast hi.bounds.2
  simp only [hull,rect,directAt,min_self,min_eq_left hl.le,min_eq_right hl.le,sub_self,
    abs_zero,abs_of_pos (sub_pos.mpr hl),abs_sub_comm (I.l:ℝ) I.r,
    Infinity.diagonal,Infinity.F,Segment.length,entropy,Real.log_zero,
    Rat.cast_sub,Trace.G,gammaFee]
  ring

theorem direct (hi : I.Good s) (hj : J.Good s) (hji : J.B ≤ I.A) :
    same 1 I J * hull directAt I J = separateVia I J Infinity.four / 4 := by
  have hl : (I.l:ℝ) < I.r := by exact_mod_cast hi.bounds.2
  have hk : (J.l:ℝ) < J.r := by exact_mod_cast hj.bounds.2
  have ha : (I.r:ℝ) ≤ J.l := by
    have hp : 0 < (J.B:ℚ) := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 20) (hj.1.trans hj.2.1.le)
    exact_mod_cast div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 20) hp
      (by exact_mod_cast hji : (J.B:ℚ) ≤ I.A)
  rw [separateVia,ite_eq_left hji]
  have h (x y : ℝ) (e : x ≤ y) : directAt x y =
      (-2*G*x + entropy (y-x) + 2*entropy x)/4 := by
    rw [directAt,min_eq_left e,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
  unfold same hull rect
  rw [h I.r J.r (ha.trans hk.le),h I.r J.l ha,h I.l J.r (hl.le.trans (ha.trans hk.le)),
      h I.l J.l (hl.le.trans ha)]
  split <;> simp only [Infinity.four,Infinity.F,entropy,Rat.cast_sub] <;> ring

theorem pair_self (hi : I.Good s) :
    pairFee 1 I I = 2 * Infinity.diagonal I + (interaction I I + interaction I I) := by
  rw [← diagonal hi,pairFee,same,ite_eq_left rfl,reflected]
  simp only [interaction,separateVia,ite_eq_right hi.2.1.not_ge]
  ring

theorem pair_lower (hi : I.Good s) (hj : J.Good s) (hji : J.B ≤ I.A) :
    pairFee 1 I J = interaction I J + interaction J I := by
  have hr : reflectedVia J I Infinity.four = reflectedVia I J Infinity.four := by
    rw [reflectedVia,reflectedVia,add_comm J.r I.r,add_comm J.l I.r,add_comm J.r I.l,
      add_comm J.l I.l,Infinity.four,Infinity.four]
    ring
  have hz : separateVia J I Infinity.four = 0 :=
    ite_eq_right (by have := hj.2.1;have := hi.2.1;omega)
  rw [pairFee,direct hi hj hji,reflected,interaction,interaction,hz,hr]
  ring

#print axioms pair_lower
end Charges
end ErdosWoods.Comparison.Orders.Radicals
