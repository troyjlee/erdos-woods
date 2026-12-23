import Three.Ambient.Increment

/-! # Translated coordinate equations at depth one and two -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Three.Ambient
open MvPolynomial Simultaneous ErdosWoods.Three.Witt
open Compact (Slot)

open WittVector
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {a b : Point p K} {P : RingAt K}

def base (a : Point p K) (i : Axis) := WittVector.map (C : K →+* RingAt K) (a i)
def shifted (a : Point p K) (i : Axis) := WittVector.map (translate a) (point p K i)

theorem low_shift (a : Point p K) (i : Axis) :
    lo (shifted a i) = lo (base a i) + lo (point p K i) := by
  rw [shifted,lo_map,lo_point,translate_X,value]
  change (move a i).coeff 0 = _
  rw [← lo_eq,move,map_add,base,lo_point]

theorem high_shift (a : Point p K) (i : Axis) (h : depth i = 2) :
    hi (shifted a i) = hi (base a i) + hi (point p K i) -
      cross p (lo (base a i)) (lo (point p K i)) := by
  rw [shifted,hi_map,hi_point _ _ i h,translate_X,value]
  change hi (move a i) = _
  rw [move,hi_add,base,hi_point p K i h]

theorem shifted_long (a : Point p K) (i : Axis) (h : depth i = 2) :
    Close (order K (standard p)) (shifted a i) (base a i) := by
  have e : lo (shifted a i - base a i) = lo (point p K i) := by
    rw [map_sub,low_shift,add_sub_cancel_left]
  have t : hi (shifted a i - base a i) = hi (point p K i) := by
    have q := hi_add (base a i) (shifted a i - base a i)
    rw [add_sub_cancel,e,high_shift a i h] at q
    exact (add_left_cancel (sub_left_inj.mp q)).symm
  constructor
  · rw [e,lo_point]
    simpa [standard,fst,h] using order_X K (standard p) (fst i)
  rw [t,hi_point p K i h]
  exact order_X K (standard p) (snd i h)

theorem shifted_short (a : Point p K) (i : Axis) (h : depth i = 1) :
    (order K (standard p)).ge p (lo (shifted a i) - lo (base a i)) := by
  rw [low_shift,add_sub_cancel_left,lo_point]
  simpa [standard,fst,h] using order_X K (standard p) (fst i)

theorem origin_shift (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (P : RingAt K) :
    translate (0:Point p K) P = P := by
  have e : translate (0:Point p K) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c;exact translate_C _ _
    intro j
    rw [translate_X, RingHom.id_apply]
    have h : move (0:Point p K) = point p K := by
      funext i
      rw [move,Pi.zero_apply,map_zero,zero_add]
    rw [h,value_point]
  rw [e,RingHom.id_apply]

theorem local_zero {T : Finset Axis} (K : Type) [Field K] (p : ℕ) [Fact p.Prime]
    (j : Index) (h : j.val.1 ∈ T) :
    (translated T (0:Point p K)).ge (standard p j) (X j) := by
  change (order K (onSet p T)).ge _ (translate (0:Point p K) (X j))
  rw [origin_shift]
  have b := order_X K (onSet p T) j
  have z : onSet p T j = standard p j := ite_eq_left h
  rw [z] at b
  exact b

#print axioms shifted_long
#print axioms local_zero
end ErdosWoods.Three.Ambient
