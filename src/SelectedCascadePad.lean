import SelectedCascadeGrant
import SelectedCascadeFlightCost

/-!
# Making room for a correction at the initial edge

In a rectangular dilation grid, two columns meeting on a page need
not start together. We can expose a triangular change among the
initial rows, and a projection from already active paths. Clearing
the denominator in that projection uses a fixed amount of the initial
edge score. We transfer exactly the same amount to the lower request.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}


structure Pad (S : Mux.Schedule P v κ) (T : ℝ) (i : D) extends Grant S T i where
  w : ℝ
  pos : 0 ≤ w
  spare : w < f.rank 0
  small : w ≤ f.edge 0
  guard : ∀ r, 0 < r → 0 < f.curve.full r → f.rank 0 / r ≤ f.level 0

namespace Pad
open Flight

variable {i : D} (H : Pad S T i)

def initial (r : ℝ) :=
  max (max 0 (H.f.level 0 - (H.f.rank 0 - H.w)/r))
      (max 0 (H.f.curve.cap r - (H.f.edge 0 - H.w)/r))

def finalReq (r : ℝ) :=
  max (H.initial r) (max 0 (H.f.curve.full r - (H.f.edge 0 - H.w)/r))

def low : Fin (N+1) → ℝ → ℝ :=
  Fin.cases H.initial fun j => H.f.low j.succ

def high : Fin (N+1) → ℝ → ℝ :=
  Fin.cases H.finalReq fun j => H.f.high j.succ

@[simp] theorem low_zero : H.low 0 = H.initial := rfl
@[simp] theorem high_zero : H.high 0 = H.finalReq := rfl
@[simp] theorem low_succ (j : Fin N) : H.low j.succ = H.f.low j.succ := by simp [low]
@[simp] theorem high_succ (j : Fin N) : H.high j.succ = H.f.high j.succ := by simp [high]

theorem radial_initial : Radial 0 H.initial :=
  (Radial.hinge _ _ (sub_pos.mpr H.spare)).sup
    (H.ok.valid.radial_cap.tilt (sub_nonneg.mpr H.small))

theorem radial_final : Radial 0 H.finalReq :=
  H.radial_initial.sup (H.ok.valid.radial_full.tilt (sub_nonneg.mpr H.small))

theorem lower (j) : Radial 0 (H.low j) := by
  cases j using Fin.cases with
  | zero => exact H.radial_initial
  | succ k => simpa only [low_succ] using radial_low H.ok k.succ

theorem upper (j) : Radial 0 (H.high j) := by
  cases j using Fin.cases with
  | zero => exact H.radial_final
  | succ k => simpa only [high_succ] using radial_high H.ok k.succ

theorem raised {r : ℝ} (hr : 0 < r) :
    H.initial r ≤ H.f.low 0 r + H.w/r := by
  have hw := div_nonneg H.pos hr.le
  unfold initial Flight.low start
  rw [edge_zero,sub_div,sub_div]
  grind

theorem increment {r : ℝ} (hr : 0 < r) :
    H.finalReq r - H.initial r ≤ H.f.high 0 r - H.f.low 0 r := by
  have hn := H.radial_initial.le hr
  have hk : H.f.low 0 r ≤ H.f.high 0 r := le_max_left ..
  have hM := div_nonneg (sub_nonneg.mpr H.small) hr.le
  by_cases ht : H.f.curve.full r ≤ 0
  · unfold finalReq
    rw [max_eq_left (max_le hn (by linarith)),sub_self]
    exact sub_nonneg.mpr hk
  have hg := H.guard r hr (lt_of_not_ge ht)
  unfold finalReq initial Flight.high Flight.low Flight.start
  rw [source_zero, edge_zero, sub_div, sub_div]
  grind

theorem paid (j) {r : ℝ} (hr : 0 < r) :
    H.high j r - H.low j r ≤ H.f.high j r - H.f.low j r := by
  cases j using Fin.cases with
  | zero => exact H.increment hr
  | succ k => simp

theorem ordered (j) (r : ℝ) : H.low j r ≤ H.high j r := by
  cases j using Fin.cases with
  | zero => exact le_max_left ..
  | succ k =>
    rw [low_succ,high_succ]
    exact le_max_left ..

#print axioms paid
end Pad
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
