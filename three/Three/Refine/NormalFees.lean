import Three.Refine.NormalChosen
import Three.Refine.WideMass

/-!
# Per-coordinate fees in the wider box

Only the eight depth-one shifts have a nonzero Gaussian loss.
Each encounters at most seven previous shifts of depth one, and
each of these costs a factor at most exp(0.10321).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory
noncomputable section
namespace ErdosWoods.Three.Refine.Normal
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open Volume Volume.Two Ambient Threshold
open Box (Labels count upperOnly order_le)

def params (σ : ℝ) : w478944 := parameters (Fintype.card Labels) 2 a e σ apertures

def home (σ : ℝ) : ℝ := Box.origin (params σ) σ
def outlier (σ : ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real {ω | ∃ β : Labels, (params σ).R ≤ (ω β).2}
def shift (σ : ℝ) (I : Finset Labels) (β : Labels) : ℝ :=
  if β ∈ I then (⌈(params σ).N⌉₊:ℝ) else 0
def moved (σ : ℝ) (I : Finset Labels) : ℝ := Box.displaced (params σ) σ (shift σ I)

def surcharge (j : ℕ) : ℝ := if j = 0 then 2*(10321/100000) else 10321/100000
def fee (I : Finset Labels) (β : Labels) : ℝ := 2/100000 + if β ∈ I then surcharge β.1.2 else 0

theorem gap {σ : ℝ} (h : m ≤ σ) :
    4*(params σ).Δ + (params σ).N + 24 ≤ 6667/100000*σ := by
  norm_num [params,parameters,apertures,radius,W]
  linarith only [huge σ h]

theorem fee_prefix (I : Finset Labels) (hI : upperOnly I) :
    (∏ β, Real.exp (fee I β)) ≤ Real.exp (38/100000 + (I.card:ℝ)*(10321/100000)) := by
  have eq : ∀ β, fee I β = 2/100000 + if β ∈ I then 10321/100000 else 0 := by
    intro β
    by_cases hβ : β ∈ I
    · simp only [fee,surcharge,hI β hβ]
      norm_num
    · simp [fee,hβ]
  simp only [←Real.exp_sum,eq,Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul,count,Finset.sum_ite_mem,Finset.univ_inter]
  norm_num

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
    norm_num [w957165,hj,params,parameters,apertures,radius,shift,fee,hb,surcharge,a,W] at hk ⊢ <;>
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
  refine Box.transported (by linarith) hd b c d hr (shift σ I) (fee I) ?_ (variance h I) hu
  intro β
  unfold shift
  split_ifs
  · exact (Nat.ceil_lt_add_one (by linarith only [b,hd] : 0 ≤ P.N)).le
  · linarith only [b,hd]

theorem mass_bounds {σ : ℝ} (h : m ≤ σ) :
    (5/4)^19 * (4 * quarter depth 2 a e apertures) ≤ home σ ∧ outlier σ ≤ 1/σ :=
  Wide.origin_bound (admissible σ h)

end ErdosWoods.Three.Refine.Normal
