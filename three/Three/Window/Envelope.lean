import Three.Window.Scale
import Three.Refine.NormalRate
import Three.Refine.WideMass

/-!
# Per-coordinate fees in the wider box

Only the five depth-one shifts have a nonzero Gaussian loss.
Each encounters at most four previous shifts of depth one, and
each of these costs a factor at most exp(0.18144).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory
noncomputable section
namespace ErdosWoods.Three.Window.Broad
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open Volume Volume.Two Ambient
open Refine.Box (Labels count upperOnly order_le)

def params (σ : ℝ) : w478944 := parameters (Fintype.card Labels) 2 a e σ apertures

def home (σ : ℝ) : ℝ := Refine.Box.origin (params σ) σ
def outlier (σ : ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real {ω | ∃ β : Labels, (params σ).R ≤ (ω β).2}
def shift (σ : ℝ) (I : Finset Labels) (β : Labels) : ℝ :=
  if β ∈ I then (⌈(params σ).N⌉₊:ℝ) else 0
def moved (σ : ℝ) (I : Finset Labels) : ℝ := Refine.Box.displaced (params σ) σ (shift σ I)

open Refine.Normal (surcharge fee fee_prefix)

theorem gap {σ : ℝ} (h : m ≤ σ) :
    4*(params σ).Δ + (params σ).N + 24 ≤ 14287/100000*σ := by
  norm_num [params,parameters,apertures,radius,W]
  linarith only [huge σ h]

theorem variance {σ : ℝ} (h : m ≤ σ) (I : Finset Labels) (β : Labels) :
    2*(params σ).A*((params σ).Δ+6+shift σ I β)+(2*(params σ).Δ)^2 ≤
      2 * (((w957165 depth β:ℝ)+1)*σ^2) * (fee I β - 1/100000) := by
  have hσ : 0 ≤ σ := by linarith only [huge σ h]
  have h2 := mul_le_mul_of_nonneg_left (huge σ h) hσ
  have hn : 0 ≤ (params σ).N := by
    norm_num [params,parameters,apertures]
    positivity
  have hk := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hn).le hσ
  have cases : β.1.2 = 0 ∨ β.1.2 = 1 := by have := order_le β; omega
  rcases cases with hj|hj <;> by_cases hb : β ∈ I <;>
    norm_num [w957165,hj,params,parameters,apertures,radius,shift,Refine.Normal.fee,hb,surcharge,a,W] at hk ⊢ <;>
    linarith only [h2,hσ,hk]

theorem moved_bound {σ : ℝ} (h : m ≤ σ) {I : Finset Labels}
    {u : ℝ} (hu : (∏ β, Real.exp (fee I β)) ≤ Real.exp u) :
    moved σ I ≤ Real.exp u * home σ := by
  let P := params σ
  have hσ := huge σ h
  have hd : 2400000 ≤ P.Δ := by
    norm_num [P,params,parameters,radius,apertures,W]
    linarith only [hσ]
  have g := (admissible σ h).geometry
  change Geometry _ _ _ _ P at g
  obtain ⟨-,b,_,c,d,_⟩ := g
  have hr : 2*P.Δ ≤ P.R := by
    change 2*P.Δ ≤ σ^2
    nlinarith only [b,c,d,hσ]
  refine Refine.Box.transported (by linarith) hd b c d hr (shift σ I) (fee I) ?_ (variance h I) hu
  intro β
  unfold shift
  split_ifs
  · exact (Nat.ceil_lt_add_one (by linarith only [b,hd] : 0 ≤ P.N)).le
  · linarith only [b,hd]

theorem mass_bounds {σ : ℝ} (h : m ≤ σ) :
    (5/4)^16 * (4 * quarter depth 2 a e apertures) ≤ home σ ∧ outlier σ ≤ 1/σ :=
  Refine.Wide.origin_bound (admissible σ h)

end ErdosWoods.Three.Window.Broad
