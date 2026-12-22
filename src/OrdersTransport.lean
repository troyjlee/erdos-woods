import OAI.NumberTheory.Beal.JetBounds.BoundedProbes

/-!
# Elimination with bounded probes

The single-coefficient kernel calculus in OAI's JetBounds.Coefficients
has an analogue for arbitrary rectangular maps. In particular one can
test containment modulo already eliminated rows by pulling back, provided
the error term contains the kernel on a prescribed ambient probe.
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

def ker (f : ∀ i, Y i →+ X i) (A : BProbe L I X) : BProbe L I X :=
  ⟨A.raw.transfer f (Probe.tap 0),
    (Probe.le_transfer_iff f A.raw (Probe.tap 0) (a := 0) (P := Probe.tap 0) le_rfl).mpr ⟨A.floor, (Probe.pull_tap f 0).le⟩,
    bd_of_le (P := A) (Probe.transfer_le f A.raw (Probe.tap 0))⟩

theorem le_ker : A ≤ ker f R ↔ A ≤ R ∧ A.pull f = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff f R.raw A.raw (a := 0) (P := Probe.tap 0) le_rfl

theorem ker_le (f : ∀ i, Y i →+ X i) (A : BProbe L I X) : ker f A ≤ A :=
  (le_ker.mp le_rfl).1

@[simp] theorem ker_pull (f : ∀ i, Y i →+ X i) (A : BProbe L I X) :
    (ker f A).pull f = ⊥ :=
  (le_ker.mp le_rfl).2

theorem ker_mono (f : ∀ i, Y i →+ X i) (h : A ≤ B) : ker f A ≤ ker f B :=
  le_ker.mpr ⟨(ker_le _ _).trans h, ker_pull ..⟩

theorem ker_eq (hl : ker f R ≤ A) (hu : A ≤ R) : ker f A = ker f R :=
  le_antisymm (ker_mono _ hu) (le_ker.mpr ⟨hl, ker_pull ..⟩)

theorem cap_ker (f : ∀ i, Y i →+ X i) (A : BProbe L I X) :
    (ker f A).cap = A.cap - (A.pull f).cap := by
  rw [← defect_bot (A.pull f)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer f A.raw (a := 0) (P := Probe.tap 0) le_rfl

/-- The exact comparison modulo the kernel, with no injectivity assumption. -/
theorem lift_le (hA : A ≤ R) (hB : B ≤ R) (h : A.pull f ≤ B.pull f) :
    A ≤ B ⊔ ker f R := by
  have h₁ : ker f R ≤ B ⊔ ker f R := le_sup_right
  have h₂ : B ⊔ ker f R ≤ R := sup_le hB (ker_le _ _)
  have h₃ := congrArg cap (ker_eq (h₁.trans le_sup_right) (sup_le hA h₂))
  have h₄ := congrArg cap (ker_eq h₁ h₂)
  rw [cap_ker, pull_sup, pull_sup, ker_pull, sup_bot_eq, sup_eq_right.mpr h] at h₃
  rw [cap_ker, pull_sup, ker_pull, sup_bot_eq] at h₄
  apply sup_eq_right.mp
  exact (eq_of_cap_le le_sup_right (le_of_eq (sub_left_inj.mp (h₃.trans h₄.symm)))).symm

theorem lift_le_of (hA : A ≤ R) (hB : B ≤ R) (h : A.pull f ≤ B.pull f)
    {D : BProbe L I X} (hD : ker f R ≤ D) : A ≤ B ⊔ D :=
  (lift_le hA hB h).trans (sup_le_sup_left hD B)

/-- Transport a kernel bound through one elimination. The intermediate
ambient probe can be larger than the new ambient probe. -/
theorem step {R' : BProbe L I X} {g : ∀ i, Z i →+ Y i}
    (hA : ker f R ≤ A) (hB : B ≤ R) (hR : R' ≤ R)
    (h : ker g (R'.pull f) ≤ B.pull f) :
    ker (fun i => (f i).comp (g i)) R' ≤ B ⊔ A := by
  refine lift_le_of ((ker_le _ _).trans hR) hB ?_ hA
  refine le_trans (le_ker.mpr ⟨pull_mono f (ker_le _ _), ?_⟩) h
  rw [pull_pull, ker_pull]

#print axioms step

end ErdosWoods.Comparison.Orders.Transport
