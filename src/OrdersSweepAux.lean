import OrdersSweepPair

/-!
# Supplementary finite residues in a sweep
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}

open Finset
open scoped Classical
variable {t h : ℝ} {C : Type} [Fintype C]
variable (V : C → Type) [∀ i, Finite (V i)] [∀ i, AddCommGroup (V i)]


def auxTap (L : Series u) (I : Sector) (e : C → ℝ) : BProbe L I (fun _ => ∀ i, V i) :=
  univ.sup fun i => (tap (e i)).pull (fun _ => Pi.evalAddMonoidHom V i)

def residueCredit (e : C → ℝ) := ∑ i, e i * Real.log (Nat.card (V i))

theorem cap_auxTap (L : Series u) (I : Sector) {e : C → ℝ} (he : ∀ i, 0 ≤ e i) :
    (auxTap V L I e).cap = residueCredit V e := by
  let F := fun i => (tap (e i) : BProbe L I (fun _ => V i))
  have H : (auxTap V L I e).cap = ∑ i, (F i).cap := by
    apply le_antisymm ((cap_finset_sup_le _ _).trans (Finset.sum_le_sum fun _ _ => cap_pull_le _ _))
    rw [← scale_le u I,map_sum,scale_cap]
    simp_rw [scale_cap]
    rw [← Probe.len_pi (X:=fun i _ => V i)]
    apply Probe.len_mono
    refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
    have h₁ : (F i).pull (fun _ => Pi.evalAddMonoidHom V i) ≤ auxTap V L I e :=
      le_sup (f:=fun a => (F a).pull (fun _ => Pi.evalAddMonoidHom V a)) (mem_univ i)
    exact (has_pull.mp (hx.mono (raw_mono h₁))).2
  rw [H,residueCredit]
  exact Finset.sum_congr rfl fun i _ => cap_tap (he i)

theorem auxTap_le (L : Series u) (I : Sector) {e : C → ℝ} (he : ∀ i, e i ≤ h) :
    auxTap V L I e ≤ tap h := by
  refine Finset.sup_le fun i _ => ?_
  refine (pull_mono _ (tap_mono (he i))).trans ?_
  refine Probe.le_iff.mpr fun W x hx => has_pull.mpr ⟨?_,tap_map hx _⟩
  exact hx.mono (BProbe.floor _)

theorem cool_tap {Y : Type} [Finite Y] [AddCommGroup Y]
    (L : Series u) (I : Sector) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    (tap (t+h) : BProbe L I (fun _ => Y)).cool t = tap h := by
  apply raw_injective
  rw [raw_cool _ ht,raw_tap (add_nonneg ht hh),Probe.shift_tap,up_add,add_comm (up t),
    add_neg_cancel_right,raw_tap hh]
  exact sup_eq_left.mpr (by simpa only [raw_tap hh] using
    (BProbe.floor (tap h : BProbe L I (fun _ => Y))))

theorem cool_auxTap (L : Series u) (I : Sector) {e : C → ℝ}
    (ht : 0 ≤ t) (he : ∀ i, 0 ≤ e i) :
    (auxTap V L I (fun i => t + e i)).cool t = auxTap V L I e := by
  rw [auxTap,cool_finset_sup,auxTap]
  exact Finset.sup_congr rfl fun i _ => by rw [cool_pull,cool_tap L I ht (he i)]

#print axioms cap_auxTap
#print axioms cool_auxTap
end ErdosWoods.Comparison.Orders.Tree.Sweep
