import OrdersSweepBlocks

/-!
# Product with a second, independent additive alphabet
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) {I : Sector}
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

variable {X Y : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]


def paired (R : BProbe L I X) (S : BProbe L I Y) :
    BProbe L I (fun i => X i × Y i) :=
  R.pull (fun i => AddMonoidHom.fst (X i) (Y i)) ⊔
    S.pull (fun i => AddMonoidHom.snd (X i) (Y i))

theorem cap_paired (R : BProbe L I X) (S : BProbe L I Y) :
    (paired R S).cap = R.cap + S.cap := by
  refine le_antisymm ((cap_sup_le _ _).trans
    (add_le_add (cap_pull_le _ _) (cap_pull_le _ _))) ?_
  rw [← scale_le u I, map_add, scale_cap,scale_cap,scale_cap,←Probe.len_prod]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_prod.mpr ?_
  obtain ⟨h,g⟩ := World.has_sup.mp hx
  exact ⟨(has_pull.mp h).2,(has_pull.mp g).2⟩

theorem cap_paired_mono {R R' : BProbe L I X} {S S' : BProbe L I Y}
    (hr : R ≤ R') (hs : S ≤ S') : paired R S ≤ paired R' S' :=
  sup_le_sup (pull_mono _ hr) (pull_mono _ hs)

theorem read_paired (R : BProbe L I X) (S : BProbe L I Y)
    {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
    (f : ∀ i, Z i → X i × Y i) :
    (paired R S).read f = R.read (fun i z => (f i z).1) ⊔ S.read (fun i z => (f i z).2) := by
  rw [paired,read_sup,read_pull,read_pull]
  rfl

variable {U V : Type} [Finite U] [AddCommGroup U] [Finite V] [AddCommGroup V]

theorem paired_tap (L : Series u) (I : Sector) (t : ℝ) :
    paired (tap t : BProbe L I (fun _ => U)) (tap t : BProbe L I (fun _ => V)) = tap t := by
  have eq : paired (tap t : BProbe L I (fun _ => U)) (tap t : BProbe L I (fun _ => V)) ≤
      tap t := by
    apply sup_le
    · refine Probe.le_iff.mpr fun W x hx => has_pull.mpr ⟨?_,tap_map hx _⟩
      exact hx.mono (BProbe.floor _)
    · refine Probe.le_iff.mpr fun W x hx => has_pull.mpr ⟨?_,tap_map hx _⟩
      exact hx.mono (BProbe.floor _)
  refine eq_of_cap_le eq ?_
  by_cases h : 0 ≤ t
  · rw [cap_paired,cap_tap h,cap_tap h,cap_tap h,Nat.card_prod,Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne'),mul_add]
  · have ht (U : Type) [Finite U] [AddCommGroup U] :
        (tap t : BProbe L I (fun _ => U)) = ⊥ :=
      le_bot_iff.mp ((tap_mono (le_of_not_ge h)).trans_eq tap_zero)
    simp only [cap_paired,ht,cap_bot,add_zero,le_refl]

#print axioms cap_paired
#print axioms paired_tap
end ErdosWoods.Comparison.Orders.Tree.Sweep
