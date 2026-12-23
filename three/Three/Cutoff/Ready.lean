import Three.Precision.Lattice
import Three.Arithmetic.Selection
import Three.Cutoff.Choose
import Three.Cutoff.Solution
import Three.WeightsLift.Prime
import Three.Slopes.Estimates
import Three.Arithmetic.Numbers

/-! # Combining the arithmetic estimates at the exact cutoff -/

set_option autoImplicit false
set_option exponentiation.threshold 2600
set_option maxRecDepth 1600
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Cutoff
open Precision
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)
open w403962 w403962.w816080
open w439130.G (w036615)
open Arithmetic (Atom Allowed Bounded LatticeData Query send)
variable {A : v746865} {d : v622112 A} {n k w D : ℕ} {ε : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {K : w444176 d n}

open Arithmetic (adjusted initial)
open Volume.Paper
open Rule (capacity R)
open Bridge (scale)
open Charts (graph tolerance Ready)

theorem framesFor {s : Volume.Scale} {m : ℕ} (bounded : Bounded adjusted s.base scale)
    (δ_upper : s.δ ≤ 1) {K : w444176 d 2} (h : Solution K)
    (cap : capacity ≤ K.Q) (large : scale ≤ K.Q) (slack : 2*m ≤ K.Q^60)
    (err : 6/(K.Q:ℝ)^4 ≤ ε)
    (bound : ∀ {a : v235887 K adjusted.dep adjusted.τ}, (V : a.v295377) →
      w554842 K adjusted.dep adjusted.τ → Estimates V ε) :
    Arithmetic.Frames adjusted s.base scale capacity m (K.Q^12) K.J ε
      (graph.list s initial) := by
  have big : 22 ≤ K.Q := le_trans (by decide +kernel : 22 ≤ scale) large
  have hs : w554842 K adjusted.dep adjusted.τ :=
    ⟨bounded.wf.dep,bounded.tau,graph.card22.trans big,graph.card22⟩
  have cnt : adjusted.rules.length ≤ K.Q := (show 1 ≤ 22 by decide).trans big
  have small := graph.admitted bounded δ_upper Arithmetic.origin
  have control := controlled graph bounded
  have sum := graph.sizes s initial bounded.wf
  exact Arithmetic.select_with (T:=adjusted) (s:=s.base) (k:=scale) (w:=capacity) (m:=m)
    (D:=K.Q^12) (ε:=ε) (xs:=graph.list s initial) K h.num hs cnt large (sum.trans cap) small le_rfl slack err
    (WeightsLift.prime h.num h.supply h.pos hs graph.card22 (adjusted.rules.map (·.ω)))
    (fun a => choose_frame a h.num hs graph.card22 h.supply)
    (fun _ V _ _ => fits (T:=adjusted) V h.num (bound V hs) control cap le_rfl)

theorem frames {K : w444176 d 2} (h : Solution K)
    (cap : capacity ≤ K.Q) (large : scale ≤ K.Q) (slack : 2*m ≤ K.Q^60)
    (err : 6/(K.Q:ℝ)^4 ≤ ε)
    (bound : ∀ {a : v235887 K adjusted.dep adjusted.τ}, (V : a.v295377) →
      w554842 K adjusted.dep adjusted.τ → Estimates V ε) :
    Arithmetic.Frames adjusted s.base scale capacity m (K.Q^12) K.J ε
      (graph.list s initial) := by
  exact framesFor Charts.bounded δ_upper h cap large slack err bound

theorem ready {K : w444176 d 2} (h : Solution K) (hq : K.Q = R) :
    Ready (K.Q^12) K.J := by
  have cost : 160/(K.Q:ℝ)^4 ≤ tolerance := by
    rw [hq]
    exact div_le_div_of_nonneg_right (by norm_num : (160:ℝ) ≤ 256) (by positivity)
  refine frames (ε:=tolerance) h (by rw [hq]; decide +kernel) (by rw [hq]; decide +kernel)
    (by rw [hq]; decide +kernel) ?_ (fun V hs => Slopes.estimates_of_error V h.num h.neg hs cost)
  exact (div_le_div_of_nonneg_right (by norm_num : (6:ℝ) ≤ 160) (by positivity)).trans cost

theorem arithmetic : Rule.Arithmetic (2^31403743) (R^12) := by
  apply Charts.conclude
  intro J hj
  rw [Nat.cast_pow, Nat.cast_ofNat] at hj
  obtain ⟨t,_,r,p⟩ := Arithmetic.at_cutoff hj
  obtain ⟨A,d,K,h,hq,rfl⟩ := solution r (by decide +kernel : 3450873173395281893717377931138512726225554486085193277581262111899648 ≤ R) le_rfl p
  exact ⟨r.Jpos,by simpa only [hq] using ready h hq⟩

theorem estimate : Threshold.Estimate Threshold.cutoff := Rule.sharp arithmetic

#print axioms estimate
end ErdosWoods.Three.Cutoff
