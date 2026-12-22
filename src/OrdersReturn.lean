import OrdersTransport

/-!
# Lift a common reading across a prefix

The base probe is the kernel of pullback by the prefix inclusion.
On the interval above that base, capacities increase by the fixed
capacity of the base. This form only needs a lower bound on a common
reading, so no choice of a canonical meet downstairs is required.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Transport
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {A B R : BProbe L I X} {f : ∀ i, Y i →+ X i}

def restore (f : ∀ i, Y i →+ X i) (R : BProbe L I X) (C : BProbe L I Y) :
    BProbe L I X :=
  ⟨R.raw.transfer f C.raw,
    (Probe.le_transfer_iff f R.raw (Probe.tap 0) C.floor).mpr
      ⟨R.floor,(Probe.pull_tap _ _).le.trans C.floor⟩,
    bd_of_le (P := R) (Probe.transfer_le f R.raw C.raw)⟩

variable {C : BProbe L I Y}

theorem restore_le (f : ∀ i, Y i →+ X i) (R : BProbe L I X) (C : BProbe L I Y) :
    restore f R C ≤ R := Probe.transfer_le _ _ _

theorem ker_le_restore (f : ∀ i, Y i →+ X i) (R : BProbe L I X) (C : BProbe L I Y) :
    ker f R ≤ restore f R C := by
  refine (Probe.le_transfer_iff f R.raw (ker f R).raw C.floor).mpr ⟨ker_le f R, ?_⟩
  exact (raw_mono (ker_pull f R).le).trans C.floor

theorem restore_pull (h : C ≤ R.pull f) : (restore f R C).pull f = C := by
  apply raw_injective
  exact (Probe.pull_transfer f R.raw C.floor).trans (inf_eq_left.mpr h)

theorem restore_cap (h : C ≤ R.pull f) :
    (restore f R C).cap = (ker f R).cap + C.cap := by
  have hk := ker_eq (ker_le_restore f R C) (restore_le f R C)
  have hd := cap_ker f (restore f R C)
  rw [hk,restore_pull h] at hd
  exact (sub_eq_iff_eq_add.mp hd.symm)

theorem restore_bound (h : C ≤ A.pull f) (ha : A ≤ R) : restore f R C ≤ A ⊔ ker f R :=
  lift_le (restore_le _ _ _) ha ((restore_pull (h.trans (pull_mono _ ha))).le.trans h)

theorem preserve_tap {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
    {H : ℝ} (hh : 0 ≤ H) {g : ι → (Y →+ X)}
    (hi : ∀ᶠ i in u, Function.Injective (g i)) :
    (BProbe.tap (L:=L) (I:=I) H).pull g = BProbe.tap H := by
  refine le_antisymm ((le_tap hh).mpr ((ceil_tap hh).pull hh g)) ?_
  apply Probe.le_iff.mpr
  intro W x hx
  have hy := (has_pull.mp hx).2
  rw [raw_tap hh] at hy
  rw [raw_tap hh]
  refine (tap_map hy (fun i => Function.invFun (g i))).congr ?_
  filter_upwards [hi] with i h
  exact funext fun w => Function.leftInverse_invFun h (x i w)

#print axioms restore_cap
#print axioms preserve_tap
end ErdosWoods.Comparison.Orders.Transport
