import OrdersFiltered
import Mathlib.Algebra.Order.Field.Basic

/-!
# From filtered comparison to the two-column inequality

The degree and even power may vary with the accuracy. In the volume
formula the local different is included only for the mean profile.
The missing centered term becomes precisely the different in the
absolute gain when all symmetric squares have been cancelled.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders
open Finset ErdosWoods.Comparison.Orders.Symmetric

variable {I U V G : Type*} [Fintype G]

def meanWeight (G : Type*) [Fintype G] (n : ℕ) :=
  (Fintype.card G : ℝ) * rank n * n^2

/-- The unnormalized excess of the absolute comparison. -/
def Absolute.excess (a : Absolute V) (s : Columns V) (l : Lifts G) :=
    (∑ v ∈ s.places, s.scale v * a.gain s l v) -
      (∑ v ∈ s.places, s.scale v * (Fintype.card G * s.flag v * s.flagHeight v)) -
      (∑ g, s.height (l.col g)) - ∑ g, s.arch (l.col g)

def Columns.excess (s : Columns V) :=
    s.totals.V - s.totals.W - s.totals.H - s.totals.A - s.totals.C

theorem Absolute.excess_eq {a : Absolute V} {s : Columns V} {l : Lifts G}
    (change : ∀ v ∈ s.places, a.Change s l v) :
    a.excess s l = l.degree * s.excess := by
  have h : ∑ v ∈ s.places, s.scale v * a.gain s l v =
      l.degree * (s.totals.V - s.totals.C) := by
    unfold Columns.totals
    dsimp only
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [gain_eq (change v hv)]
    ring
  have k : (∑ v ∈ s.places, s.scale v *
      (Fintype.card G * s.flag v * s.flagHeight v)) = l.degree * s.totals.W := by
    unfold Columns.totals
    dsimp only
    rw [mul_sum, l.card]
    exact sum_congr rfl fun v _ => by ring
  rw [excess, h, k, l.sum s.height, l.sum s.arch, Columns.excess]
  simp only [Columns.totals]
  ring

/-- Local and archimedean identities for the symmetric block.
`t` is the common mean profile before scaling by n. The heights
`d` of chosen row representatives are free, and cancel. -/
structure SymmetricData (s : Columns V) (a : Absolute V) (l : Lifts G)
    (n : ℕ) (t : Profile) (b : Bundle I U) where
  principal : V → ℝ
  d : V → ℝ
  different : b.disc = ∑ v ∈ s.places, s.scale v * a.different v
  principal_sum : t.contact = ∑ v ∈ s.places, s.scale v * principal v
  volume : b.symVolume = ∑ v ∈ s.places, s.scale v *
    (J n * (a.volume v + d v - a.contact v/2) +
       meanWeight G n * (principal v + a.different v / 2 * t.square))
  square : b.symSquare = meanWeight G n * t.square +
    J n / 2 * ∑ g, s.square (l.col g)
  flags : b.flag = J n * ∑ v ∈ s.places,
    s.scale v * (Fintype.card G * s.flag v * s.flagHeight v)
  heights : b.height - b.correction - J n * (∑ v ∈ s.places, s.scale v * d v) =
    J n * ∑ g, s.height (l.col g)
  base : b.base = meanWeight G n * t.product
  target : b.target = meanWeight G n * t.gamma + J n * ∑ g, s.arch (l.col g)

namespace SymmetricData
variable {s : Columns V} {a : Absolute V} {l : Lifts G}
  {n : ℕ} {t : Profile} {b : Bundle I U}
  (r : SymmetricData s a l n t b)

theorem volume_eq :
    b.symVolume = J n * (∑ v ∈ s.places, s.scale v * a.gain s l v) +
      J n * (∑ v ∈ s.places, s.scale v * r.d v) +
      meanWeight G n * t.contact + b.disc / 2 * b.symSquare := by
  rw [r.volume, r.principal_sum, r.different, div_eq_mul_inv]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [r.square]
  unfold Absolute.gain
  ring

include r in
theorem transfer (sq : b.Conserved) (h : b.lhs ≤ b.rhs) :
    J n * a.excess s l ≤ meanWeight G n * t.energy 0 + b.error := by
  have h₁ := b.reduce sq h
  rw [r.volume_eq, r.flags, r.base, r.target] at h₁
  unfold Absolute.excess Profile.energy
  linarith only [h₁, r.heights]

include r in
theorem small (change : ∀ v ∈ s.places, a.Change s l v)
    (hn : 0 < n) (sq : b.Conserved) (h : b.lhs ≤ b.rhs)
    (ε : ℝ) (pos : 0 < ε) (mean : t.energy 0 ≤ ε)
    (err : b.error ≤ ε * Fintype.card G * J n) :
    s.excess ≤ 14 * ε := by
  have hm : meanWeight G n * t.energy 0 ≤ Fintype.card G * (6 * J n) * ε := by
    have hmw : 0 ≤ meanWeight G n := by unfold meanWeight rank; positivity
    apply le_trans (mul_le_mul_of_nonneg_left mean hmw)
    apply mul_le_mul_of_nonneg_right _ pos.le
    rw [meanWeight, mul_assoc]
    exact mul_le_mul_of_nonneg_left (J_bound n) (Nat.cast_nonneg _)
  have k := le_trans (r.transfer sq h) (add_le_add hm err)
  rw [Absolute.excess_eq change, l.card] at k
  apply le_of_mul_le_mul_left _ (show 0 < J n * l.degree from
    mul_pos (J_pos hn) (Nat.cast_pos.mpr l.pos))
  linarith only [k]

#print axioms transfer
#print axioms small
end SymmetricData
end ErdosWoods.Comparison.Orders
