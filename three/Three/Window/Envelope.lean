import Three.Window.Scale
import Three.Simplex.Tilt
import Three.Refine.WideMass

/-!
# Per-coordinate fees in the simplex

Only the five depth-one shifts have a nonzero Gaussian loss.
Each encounters at most four previous shifts of depth one, and
each of these costs a factor at most exp(0.1683505).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory
open scoped NNReal
noncomputable section
namespace ErdosWoods.Three.Window.Broad
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open Volume Volume.Two Ambient
open Refine.Box (Labels count upperOnly order_le)

def params (σ : ℝ) : w478944 := parameters (Fintype.card Labels) 2 a e σ apertures

def var (σ : ℝ) (β : Labels) : ℝ≥0 := (((w957165 depth β:ℝ)+1)*σ^2).toNNReal

theorem var_eq {σ : ℝ} (β : Labels) :
    (var σ β:ℝ) = ((w957165 depth β:ℝ)+1)*σ^2 :=
  Real.coe_toNNReal _ (by positivity)

theorem var_ne {σ : ℝ} (hσ : 0 < σ) (β : Labels) : var σ β ≠ 0 := by
  have h : 0 < (var σ β:ℝ) := by rw [var_eq]; positivity
  exact (NNReal.coe_pos.mp h).ne'

def home (σ : ℝ) : ℝ := (Simplex.kernel (var σ)).real (Simplex.chamber (params σ) 6 0 (Simplex.free depth))
def outlier (σ : ℝ) : ℝ :=
  (w733344 (w957165 depth) (σ^2)).real {ω | ∃ β : Labels, (params σ).R ≤ (ω β).2}
def shift (σ : ℝ) (I : Finset Labels) (β : Labels) : ℝ :=
  if β ∈ I then (⌈(params σ).N⌉₊:ℝ) else 0
def moved (σ : ℝ) (I : Finset Labels) : ℝ := (Simplex.kernel (var σ)).real (Simplex.chamber (params σ) 0 (shift σ I) (Simplex.free depth))

private theorem live : ∃ β : Labels, β.1.2 = 1 := ⟨Ambient.snd .s rfl,rfl⟩

def last : Labels := live.choose

theorem last_eq : last.1.2 = 1 := live.choose_spec

def priority (β : Labels) : ℕ := if β = last then 1 else 2 * β.1.2

theorem free_eq :
    Simplex.free depth = insert last (Finset.univ.filter fun β : Labels => β.1.2 = 0) := by
  classical
  ext i
  simp [Simplex.free, Simplex.extra, live,last, or_comm]

theorem free_card : (Simplex.free depth).card = 12 := by
  rw [free_eq, Finset.card_insert_of_notMem (by simp [last_eq])]
  suffices (Finset.univ.filter fun β : Labels => β.1.2 = 0).card = 11 by omega
  let f : ↥(Finset.univ.filter fun β : Labels => β.1.2 = 0) ≃ Axis :=
    { toFun := fun i => i.val.val.1
      invFun := fun i => ⟨Ambient.fst i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      left_inv := fun i => Subtype.ext (Subtype.ext (Prod.ext rfl
        (Finset.mem_filter.mp i.property).2.symm))
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe,Fintype.card_congr f,Rule.axis_card]

open Refine.Tilt (surcharge fee fee_prefix)

theorem gap {σ : ℝ} (h : m ≤ σ) :
    (6*(Fintype.card Labels:ℝ)+3)*(params σ).Δ + (params σ).N +
      6*Fintype.card Labels + 24 ≤ 144011/1000000*σ := by
  norm_num [count,params,parameters,apertures,radius,W]
  linarith only [huge σ h]

theorem variance {σ : ℝ} (h : m ≤ σ) (I : Finset Labels) (β : Labels) :
    2*((params σ).A+(params σ).Δ)*(32*(params σ).Δ+96+shift σ I β)+(32*(params σ).Δ)^2 - 2*(shift σ I β)^2 ≤
      2 * (((w957165 depth β:ℝ)+1)*σ^2) * (fee I β - 1/100000) := by
  have hσ : 0 ≤ σ := by linarith only [huge σ h]
  have h2 := mul_le_mul_of_nonneg_left (huge σ h) hσ
  have hn : 0 ≤ (params σ).N := by
    norm_num [params,parameters,apertures]
    positivity
  have hk := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hn).le hσ
  have hq := pow_le_pow_left₀ hn (Nat.le_ceil _) 2
  have cases : β.1.2 = 0 ∨ β.1.2 = 1 := by have := order_le β; omega
  rcases cases with hj|hj <;> by_cases hb : β ∈ I <;>
    norm_num [w957165,hj,params,parameters,apertures,radius,shift,Refine.Tilt.fee,hb,surcharge,a,W] at hk hq ⊢ <;>
    linarith only [h2,hσ,hk,hq]

private theorem ranges {σ : ℝ} (h : m ≤ σ) :
    let P := params σ
    6000000 ≤ P.Δ ∧ 1000000 * P.Δ ≤ σ ∧ 16*P.Δ ≤ P.A ∧ 32*P.Δ ≤ P.R := by
  have hσ := huge σ h
  have h₂ := mul_le_mul_of_nonneg_left hσ (by linarith : 0 ≤ σ)
  norm_num [params,parameters,apertures,radius,W,a]
  repeat' first | constructor | linarith only [hσ,h₂]

theorem moved_bound {σ : ℝ} (h : m ≤ σ) {I : Finset Labels} (hI : upperOnly I) (hlast : last ∉ I)
    {u : ℝ} (hu : (∏ β, Real.exp (fee I β)) ≤ Real.exp u) :
    moved σ I ≤ Real.exp u * home σ := by
  have hσ : 0 < σ := by linarith only [huge σ h]
  obtain ⟨hd,_,ha,hr⟩ := ranges h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (show 0 ≤ home σ from measureReal_nonneg))
  refine Simplex.transfer (h := shift σ I) count free_card hd ha hr (var_ne hσ) (fee I) ?_ ?_ ?_
  · intro i hi
    unfold shift
    split
    · rename_i h
      rw [free_eq] at hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hlast h).elim
      have : i.1.2 = 0 := (Finset.mem_filter.mp hi).2
      exact (Nat.zero_ne_one (this.symm.trans (hI i h))).elim
    · rfl
  · intro i
    unfold shift
    split <;> positivity
  intro β
  rw [var_eq]
  exact variance h I β

theorem mass_bounds {σ : ℝ} (h : m ≤ σ) :
    ((1273/1000)^16 * Simplex.boost) * (4 * quarter depth 2 a e apertures) ≤
      home σ ∧ outlier σ ≤ 1/σ := by
  refine ⟨?_,(Refine.Wide.origin_bound (admissible σ h)).2⟩
  have hσ : 0 < σ := by linarith only [huge σ h]
  obtain ⟨hd,hu,ha,hr⟩ := ranges h
  refine le_trans ?_ (Simplex.initial count free_card (by linarith only [hd]) ha hr (var_ne hσ))
  unfold Simplex.amount
  let f := fun β : Labels => Real.exp (-(((2:ℕ):ℝ)*a)^2/(2*(β.1.2+1))) *
    radius (Fintype.card Labels) 2 a e apertures ^ 2 / (8*(β.1.2+1))
  have price : (1273/1000)^16 * (4 * quarter depth 2 a e apertures) =
      ∏ β, (1273/1000) * f β := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,count]
    unfold quarter f
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [mul_right_comm,price]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun β _ => by unfold f; positivity)
    ?_) Simplex.boost_nonneg
  intro β _
  refine Simplex.lower_constant hσ (i := (w957165 depth β:ℝ)+1) (by simp)
    (var_eq β) rfl ?_ hd hu (by
      norm_num [params,parameters,a]
      linarith only [hσ])
  change _ = _ * σ / σ
  field_simp

end ErdosWoods.Three.Window.Broad
