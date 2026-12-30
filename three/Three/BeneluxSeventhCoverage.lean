import Three.BeneluxSeventhLimit

/-!
# The two orientations cover every eighth sign change

With g positive and the next remainder −k negative, the integer
q = 2²⁸ − g k is positive. One of g, k is below 16384. In either
orientation the relevant fourth power is nonzero by oddness.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Turn

theorem coverage (left : ∀ {i : ℕ}, i<8192 → ahead i = true)
    (right : ∀ {i : ℕ}, i<8192 → behind i = true) : Safe := by
  intro g k gp og kp ok pos div rev
  let a := (268435456-g*k).toNat
  have eq : 268435456=a+g.toNat*k.toNat := by
    unfold a
    rw [←Int.toNat_mul gp.le kp.le]
    have := mul_pos gp kp
    omega
  by_cases sm : g<16384
  · have d := Int.natAbs_dvd_natAbs.mpr div
    rw [Int.natAbs_pow,show (g-8192).natAbs=(g.toNat-8192)+(8192-g.toNat) by omega,
      show (268435456-g*k).natAbs=a by unfold a;omega] at d
    have f := left (by omega : g.toNat/2<8192)
    unfold ahead at f
    rw [show 2*(g.toNat/2)+1=g.toNat by omega] at f
    have t := fourth_at (by omega : 0<(g.toNat-8192)+(8192-g.toNat)) d f
    have c := probe_at (by omega) (by omega) eq t
    simpa only [Bool.false_eq_true,ite_false,Int.toNat_of_nonneg gp.le,Int.toNat_of_nonneg kp.le] using c
  have small : k<16384 := by
    by_contra! large
    have h := mul_le_mul (show 16384≤g by omega) large (by decide) gp.le
    omega
  have d := Int.natAbs_dvd_natAbs.mpr rev
  rw [Int.natAbs_pow,show (32768-k).natAbs=32768-k.toNat by omega,
    show (268435456-g*k).natAbs=a by unfold a;omega] at d
  have f := right (by omega : k.toNat/2<8192)
  unfold behind at f
  rw [show 2*(k.toNat/2)+1=k.toNat by omega] at f
  have t := fourth_at (by omega : 0<32768-k.toNat) d f
  rw [Nat.mul_comm g.toNat] at eq
  have c := probe_at (by omega) (by omega) eq t
  simpa only [ite_true,Int.toNat_of_nonneg gp.le,Int.toNat_of_nonneg kp.le] using c

#print axioms coverage
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
