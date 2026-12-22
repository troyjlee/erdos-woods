import OrdersTransport

/-!
# Kernels of simultaneous coordinate measurements

The tensor identity for capacities also applies to a family of varying
finite additive groups. It lets us eliminate a full diagonal matrix
by separate one-variable kernels.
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

variable {r : Type} [Fintype r]

def coordinate (X : ι → Type) [∀ i, AddCommGroup (X i)] (a : r) (i : ι) :
    (r → X i) →+ X i := Pi.evalAddMonoidHom _ a

def bundle (F : r → BProbe L I X) : BProbe L I (fun i => r → X i) :=
  Finset.univ.sup fun a => (F a).pull (coordinate X a)

theorem member (F : r → BProbe L I X) (a : r) :
    (F a).pull (coordinate X a) ≤ bundle F :=
  Finset.le_sup (f := fun a => (F a).pull (coordinate X a)) (Finset.mem_univ a)

theorem bundle_le_iff {F : r → BProbe L I X} {Q : BProbe L I (fun i => r → X i)} :
    bundle F ≤ Q ↔ ∀ a, (F a).pull (coordinate X a) ≤ Q := by
  simp only [bundle, Finset.sup_le_iff, Finset.mem_univ, forall_const]

theorem bundle_mono {F G : r → BProbe L I X} (h : ∀ a, F a ≤ G a) : bundle F ≤ bundle G :=
  bundle_le_iff.mpr fun a => (pull_mono _ (h a)).trans (member G a)

/-- Length of independent readings on r coordinates. -/
theorem cap_bundle (F : r → BProbe L I X) :
    (bundle F).cap = ∑ a, (F a).cap := by
  apply le_antisymm ((cap_finset_sup_le _ _).trans (Finset.sum_le_sum fun _ _ => cap_pull_le _ _))
  rw [← scale_le u I, map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X := fun (_ : r) i => X i)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun a => ?_
  exact (has_pull.mp (hx.mono (raw_mono (member F a)))).2

theorem cap_coordinate (P : BProbe L I X) (a : r) :
    (P.pull (coordinate X a)).cap = P.cap :=
  cap_pull _ P (Eventually.of_forall fun _ x => ⟨fun _ => x, rfl⟩)

def diag (f : r → ∀ i, Y i →+ X i) (i : ι) : (r → Y i) →+ (r → X i) where
  toFun x a := f a i (x a)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem pull_diag (P : BProbe L I X) (f : r → ∀ i, Y i →+ X i) (a : r) :
    (P.pull (coordinate X a)).pull (diag f) =
      (P.pull (f a)).pull (coordinate Y a) := by
  rw [pull_pull, pull_pull]
  rfl

theorem bundle_diag (F : r → BProbe L I X) (f : r → ∀ i, Y i →+ X i) :
    (bundle F).pull (diag f) = bundle (fun a => (F a).pull (f a)) := by
  simp only [bundle, pull_finset_sup, pull_diag]

theorem ker_diag (F : r → BProbe L I X) (f : r → ∀ i, Y i →+ X i) :
    ker (diag f) (bundle F) = bundle (fun a => ker (f a) (F a)) := by
  symm
  apply eq_of_cap_le
  · refine le_ker.mpr ⟨bundle_mono fun _ => ker_le _ _, ?_⟩
    rw [bundle_diag]
    exact le_bot_iff.mp (bundle_le_iff.mpr fun _ => by simp)
  · rw [cap_ker, bundle_diag, cap_bundle, cap_bundle, cap_bundle, ← Finset.sum_sub_distrib]
    simp only [cap_ker, le_refl]

theorem pull_sum_le {κ : Type} (S : Finset κ) (f : κ → ∀ i, Y i →+ X i)
    (P : BProbe L I X) :
    P.pull (∑ a ∈ S, f a) ≤ S.sup (fun a => P.pull (f a)) := by
  classical
  induction S using Finset.induction with
  | empty => simp [pull_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (pull_add_le _ _ _).trans (sup_le_sup le_rfl ih)

theorem pull_eq_of_kill {P : BProbe L I X} {g : ∀ i, Y i →+ X i}
    (h : P.pull (f-g) = ⊥) : P.pull f = P.pull g := by
  have h' : P.pull (g-f) = ⊥ := by
    have ht := congrArg (fun x : BProbe L I Y => x.pull (fun i => -AddMonoidHom.id (Y i))) h
    rw [pull_pull, pull_bot] at ht
    refine Eq.trans (pull_congr _ ?_) ht
    exact Eventually.of_forall fun _ y => by simp
  apply le_antisymm
  · simpa only [sub_add_cancel, h, bot_sup_eq] using pull_add_le P (f-g) g
  · simpa only [sub_add_cancel, h', bot_sup_eq] using pull_add_le P (g-f) f

#print axioms ker_diag
end ErdosWoods.Comparison.Orders.Transport
