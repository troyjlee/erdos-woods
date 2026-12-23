import Three.Refine.Fees
import Three.Volume.Mass

/-! # Translation of the Gaussian box on the second-level coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Refine.Box
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open Volume Volume.Two Ambient Threshold
open private w558828 w050437 w430921 w643849 from P.M38660

def origin (P : w478944) (σ : ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real (P.w682062 ∩
    {ω | ∀ β : Labels, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2*P.Δ})

def displaced (P : w478944) (σ : ℝ) (τ : Labels → ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real (P.w682062 ∩
    {ω | ∀ β : Labels, P.y ω β - τ β ∈ Set.Icc P.Δ (2*P.Δ + 6)})

def home (σ : ℝ) : ℝ := origin (params σ) σ

def moved (σ : ℝ) (I : Finset Labels) : ℝ := displaced (params σ) σ (shift σ I)

def outlier (σ : ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real {ω | ∃ β : Labels, (params σ).R ≤ (ω β).2}

private def rect (P : w478944) (test : ℝ → Prop) : Set (ℝ × ℝ) :=
  {q | P.A ≤ q.1 + q.2 ∧ q.1 + q.2 < P.A + P.Δ ∧ 0 ≤ q.2 ∧ q.2 < P.R ∧ test (P.A + P.Δ - q.1)}

private abbrev marginal (σ : ℝ) (β : Labels) : Measure (ℝ × ℝ) :=
  let v := (((w957165 depth β : ℝ)+1)*σ^2).toNNReal
  (gaussianReal 0 v).prod (gaussianReal 0 v)

private theorem single {P : w478944} {σ : ℝ} (hp : 0 < σ) (hd : 2400000 ≤ P.Δ)
    (b : 16*P.Δ ≤ P.N) (c : 12*P.N ≤ σ) (d : 3*σ ≤ P.A) (hr : 2*P.Δ ≤ P.R)
    (τ F : Labels → ℝ) (β : Labels) (hk : τ β ≤ P.N+1)
    (h : 2*P.A*(P.Δ+6+τ β)+(2*P.Δ)^2 ≤
        2*((w957165 depth β+1:ℝ)*σ^2)*(F β-1/100000)) :
    (marginal σ β).real (rect P fun y => y - τ β ∈ Set.Icc P.Δ (2*P.Δ + 6)) ≤
      Real.exp (F β) * (marginal σ β).real (rect P fun y => P.Δ+6 ≤ y ∧ y < 2*P.Δ) := by
  let v := (((w957165 depth β : ℝ)+1)*σ^2).toNNReal
  have eq : (v:ℝ) = ((w957165 depth β : ℝ)+1)*σ^2 := Real.coe_toNNReal _ (by positivity)
  have hv : 0 < (v:ℝ) := by rw [eq]; positivity
  have hv' : v ≠ 0 := (NNReal.coe_pos.mp hv).ne'
  have key := ratio hv (A := P.A) (k := τ β) (c := F β) hd
    (by rw [eq];exact h)
  have hg₀ := gaussianPDFReal_nonneg 0 v 0
  have hg₁ := gaussianPDFReal_nonneg 0 v (P.A - P.Δ - 6 - τ β)
  have nd : 0 ≤ P.Δ := by linarith
  refine le_trans ?_ (key.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (w050437 hv' (R := P.R) nd (by linarith only [hd,b,c,d,hk]))
  · exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
      (w558828 hv' (R := P.R) (by linarith only [hd]) (by linarith only [b,c,d,hd]) hr)

theorem transported {P : w478944} {σ : ℝ} (hp : 0 < σ) (hd : 2400000 ≤ P.Δ)
    (b : 16*P.Δ ≤ P.N) (c : 12*P.N ≤ σ) (d : 3*σ ≤ P.A) (hr : 2*P.Δ ≤ P.R)
    (τ F : Labels → ℝ) (hk : ∀ β, τ β ≤ P.N+1)
    (h : ∀ β, 2*P.A*(P.Δ+6+τ β)+(2*P.Δ)^2 ≤
        2*((w957165 depth β+1:ℝ)*σ^2)*(F β-1/100000))
    {u : ℝ} (hu : (∏ β, Real.exp (F β)) ≤ Real.exp u) :
    displaced P σ τ ≤ Real.exp u * origin P σ := by
  unfold displaced origin
  rw [w430921 P (fun β y => y - τ β ∈ Set.Icc P.Δ (2*P.Δ+6)),
    w430921 P (fun _ y => P.Δ+6 ≤ y ∧ y < 2*P.Δ), w643849, w643849]
  have t := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => measureReal_nonneg)
    (fun β _ => single hp hd b c d hr τ F β (hk β) (h β))
  rw [Finset.prod_mul_distrib] at t
  exact t.trans (mul_le_mul_of_nonneg_right hu
    (Finset.prod_nonneg fun _ _ => measureReal_nonneg))

theorem moved_upper {σ : ℝ} (h : m ≤ σ) {I : Finset Labels} (hI : upperOnly I) :
    moved σ I ≤ Real.exp (28/1000) * home σ := by
  let P := params σ
  have hσ := huge σ h
  have hd : 2400000 ≤ P.Δ := by
    norm_num [P,params,count,parameters,radius,lengthScale,e]
    linarith only [hσ]
  have g := (admissible σ h).geometry
  change Geometry _ _ _ _ P at g
  obtain ⟨-,b,_,c,d,_⟩ := g
  have hr : 2*P.Δ ≤ P.R := by
    change 2*P.Δ ≤ σ^2
    nlinarith only [b,c,d,hσ]
  refine transported (by linarith) hd b c d hr (shift σ I) (fun β => fee β.1.2)
    ?_ (variance h I hI) fee_product
  intro β
  unfold shift
  split_ifs
  · exact (Nat.ceil_lt_add_one (by linarith only [b,hd] : 0 ≤ P.N)).le
  · linarith only [b,hd]

theorem mass_bounds {σ : ℝ} (h : m ≤ σ) :
    4 * quarter depth 2 3 e ≤ home σ ∧
    (∀ I, moved σ I ≤ Real.exp (1/2) * home σ) ∧ outlier σ ≤ 1/σ := by
  obtain ⟨v,hv,loc,move,far⟩ := gaussian bounds Axis depth 2 3 e σ (params σ)
    depth_le (admissible σ h) rfl
  exact ⟨hv.trans loc,fun I => (move rfl I).trans (mul_le_mul_of_nonneg_left loc
    (Real.exp_pos _).le),far⟩

end ErdosWoods.Three.Refine.Box
