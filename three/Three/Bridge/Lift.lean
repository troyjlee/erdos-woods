import Three.Bridge.Target

/-!
# An integral parameter with the target Witt coordinates

The primary equation is homogeneous, so it holds over ℤ even before
the inverse is reduced. The only correction is in the unit equation,
whose coordinate has length one.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Blocks (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

open Blocks.Data ErdosWoods.Three.Witt
open Blocks (Data level weight)
variable {N q : ℕ} {t : ℤ}


open WittVector

def free (a : Data N) (q : ℕ) (t : ℤ) : Axis → ℤ :=
  assemble (weight a.row) (a.X q t) (S q N t) (Y q N t) (a.T q t) (a.V q t)

theorem free_main (a : Data N) (hq : 1 < q) (hn : 2 ≤ N) (t : ℤ) :
    free a q t .r = 0 := by
  simp only [free,assemble,a.primary_eq hq hn,add_sub_cancel_left,sub_self]

theorem free_W (a : Data N) (q : ℕ) (t : ℤ) : free a q t .W = a.W q t :=
  a.repeated_eq q t

theorem free_image (a : Data N) (q : ℕ) (t : ℤ) :
    ∃ z : Params, identify (graph (weight a.row)) z = free a q t :=
  graph_surj _ _ _ _ _ _

variable [CharP K p]

omit [Fact p.Prime] in
theorem free_unit (a : Data N) (ht : Inverse q p t) : (free a q t .v : K) = 0 := by
  have h := a.unit_eq (t:K) (cast_inverse ht)
  simp only [free,assemble,a.repeated_eq,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_one]
  apply sub_eq_zero.mpr
  simpa only [S,Blocks.Data.T,V,W,Int.cast_mul,Int.cast_natCast,Int.cast_pow] using h

theorem agree (a : Data N) (hq : 1 < q) (hn : 2 ≤ N)
    (ht : Inverse q p t) (i : Axis) :
    truncate (depth i) (lift p K (special a q t) i) =
    truncate (depth i) (lift p K (free a q t) i) := by
  cases i
  · simp only [lift,special,num,den,one_mul,free,assemble,S]
  · rfl
  · rfl
  · simp [lift,free_main a hq hn,special,num]
  · rfl
  · rfl
  · rw [lift,lift,free_W]
    rfl
  rw [v_zero,map_zero,eq_comm]
  change lift p K (free a q t) .v ∈ RingHom.ker (truncate 1)
  apply (mem_ker_truncate 1 _).mpr
  intro j hj
  rw [show j = 0 by omega,← lo_eq,lift,map_intCast]
  exact free_unit a ht

theorem exists_lift (a : Data N) (hq : 1 < q) (hn : 2 ≤ N) (ht : Inverse q p t) :
    ∃ z : Params, ∀ i, truncate (depth i) (lift p K (special a q t) i) =
      truncate (depth i) (lift p K (identify (graph (weight a.row)) z) i) := by
  obtain ⟨z,hz⟩ := free_image a q t
  exact ⟨z,by rw [hz];exact agree a hq hn ht⟩

#print axioms exists_lift
end ErdosWoods.Three.Bridge
