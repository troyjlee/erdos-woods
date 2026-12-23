import Three.Cutoff.Ready
import Three.MeanScale.Reduce
import Three.MeanScale.AllErrors

/-! # Simultaneous frames at the geometric mean scale -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.MeanScale
open w357961 w357961.w075803 w357961.w903466 w439130
open w439130.G (w036615 w536022)
open w403962 w403962.w816080
variable {A : v746865} {d : v622112 A} {n : ℕ} {K : w444176 d n}
open w403962.w816080.v235887
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {a : v235887 K dep τ}
open w403962.w816080.v235887.v295377
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867)

open Arithmetic (Bounded adjusted initial)
open Charts (graph)
open Rule (capacity)
open Bridge (scale)

theorem framesFor {s : Volume.Scale} {m : ℕ} (bounded : Bounded adjusted s.base scale)
    (δ_upper : s.δ ≤ 1) {K : w444176 d 2} (h : Cutoff.Solution K)
    (cap : capacity ≤ K.Q) (large : scale ≤ K.Q) (slack : 2*m ≤ K.Q^60) :
    Arithmetic.Frames adjusted s.base scale capacity m (K.Q^12) K.J (230*unitError K.Q)
      (graph.list s initial) := by
  have big : 22 ≤ K.Q := le_trans (by decide +kernel : 22 ≤ scale) large
  have hs : w554842 K adjusted.dep adjusted.τ :=
    ⟨bounded.wf.dep,bounded.tau,graph.card22.trans big,graph.card22⟩
  have cnt : adjusted.rules.length ≤ K.Q := (show 1 ≤ 22 by decide).trans big
  have small := graph.admitted bounded δ_upper Arithmetic.origin
  have control := Precision.controlled graph bounded
  have sum := graph.sizes s initial bounded.wf
  have err : 8*unitError K.Q ≤ 230*unitError K.Q :=
    mul_le_mul_of_nonneg_right (by norm_num) (rate_pos h.num).le
  refine Arithmetic.select_reducing (T:=adjusted) (s:=s.base) (k:=scale) (w:=capacity) (m:=m)
    (D:=K.Q^12) (ε:=230*unitError K.Q) (xs:=graph.list s initial) K h.num cnt large
    (sum.trans cap) small le_rfl slack err
    (WeightsLift.prime h.num h.supply h.pos hs graph.card22 (adjusted.rules.map (·.ω))) ?_
  intro a
  obtain ⟨V,fine⟩ := choose a h.num hs graph.card22 h.supply
  exact ⟨V,reduce V fine h.num hs,fun _ _ =>
    Precision.fits (T:=adjusted) V h.num (estimates V fine h.num h.neg hs) control cap le_rfl⟩

#print axioms framesFor
end ErdosWoods.Three.MeanScale
