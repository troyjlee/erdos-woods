import Three.Simultaneous.Collected

/-! # Moving order between the two Witt coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open ErdosWoods.Three.Witt
variable {E : Tests R} {D : R} {m : ℕ}

theorem reserve_cross (hx : Reserve E D m d 1 x) (hy : Reserve E D m d 1 y) :
    Reserve E D m (p*d) p (cross p x y) := by
  apply Reserve.sum
  intro i hi
  have le := (mem_Ico.mp hi).2.le
  have h := ((hy.pow i).mul (hx.pow (p-i))).mul
    (Reserve.small (E.deg.nat (p.choose i / p)))
  rwa [add_zero,add_zero,Nat.mul_one,Nat.mul_one,← Nat.add_mul,
    Nat.add_sub_of_le le] at h

variable [Fact p.Prime] {A B s Y : WittVector p R}

/-- The zero component contributes 1 and the first contributes p.
The degree budget is allowed to be larger, for example 111 and 111p. -/
structure Ready (E : Tests R) (D : R) (m d : ℕ) (A : WittVector p R) : Prop where
  low : Reserve E D m d 1 (lo A)
  high : Reserve E D m (p*d) p (hi A)

namespace Ready

theorem mono (h : Ready E D m a A) (le : a ≤ b) : Ready E D m b A :=
  ⟨h.low.mono le le_rfl,h.high.mono (Nat.mul_le_mul_left p le) le_rfl⟩

theorem add (ha : Ready E D m d A) (hb : Ready E D m d B) : Ready E D m d (A+B) := by
  constructor
  · rw [map_add];exact ha.low.add hb.low
  rw [hi_add]
  exact (ha.high.add hb.high).sub (reserve_cross ha.low hb.low)

theorem grid (l : E.deg.le d (lo A)) (h : E.deg.le (p*d) (hi A))
    (u : E.grid.ge 1 (lo A)) (v : E.grid.ge p (hi A)) :
    Ready E D m d A :=
  ⟨.lift (.grid l u),.lift (.grid h v)⟩

theorem origin (l : E.deg.le d (lo A)) (h : E.deg.le (p*d) (hi A))
    (u : E.origin.ge 1 (lo A)) (v : E.origin.ge p (hi A)) :
    Ready E D m d A :=
  ⟨.lift (.origin l u),.lift (.origin h v)⟩

/-- Handle both carries, first when recovering ρ and again for Q+ρ. -/
theorem combine {Q r : WittVector p R} (q : Ready E D m 35 Q) (hr : Ready E D m 1 r)
    (gap : Ready E D m 111 (A - Q - r)) : Ready E D m 111 A := by
  have z := (q.mono (by decide : 35 ≤ 111)).add ((hr.mono (by decide : 1 ≤ 111)).add gap)
  rwa [add_sub_cancel,add_sub_cancel] at z

theorem numerator (h : Ready E D m 111 (norm s Y))
    (hs : E.deg.le 1 (lo s)) (ht : E.deg.le p (hi s)) :
    Reserve E D m (166*p) p (top₀ s Y) ∧ Reserve E D m (166*p) p (top₁ s Y) := by
  have a := h.low.pow p
  rw [Nat.mul_one] at a
  have b : Reserve E D m (p*1) 0 (lo s^p) := .small (E.deg.pow hs p)
  constructor
  · exact (b.mul a).mono (by omega) (by omega)
  apply Reserve.sub
  · exact (b.mul h.high).mono (by omega) (by omega)
  have v := ((Reserve.small (E.deg.nat 165)).mul a).mul (Reserve.small ht)
  exact v.mono (by omega) (by omega)

end Ready
#print axioms Ready.numerator
#print axioms Ready.combine
end ErdosWoods.Three.Simultaneous
