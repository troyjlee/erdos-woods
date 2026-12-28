import Three.Simplex.Planes

/-! # Gaussian chamber mass and cost of a translation -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 v080436)

variable {B : Type} [Fintype B] [DecidableEq B] {D : Finset B} {P : w478944} {h : B → ℝ} {v : B → ℝ≥0}

def boost : ℝ := pooledCost

theorem boost_nonneg : 0 ≤ boost := pooled_pos

abbrev kernel (v : B → ℝ≥0) := Measure.pi fun i => gaussian (v i)

def amount (P : w478944) (v : B → ℝ≥0) : ℝ :=
  (∏ i, rate P (v i) * (P.Δ - 20) * (P.Δ - 20)) * boost

private theorem formula (hB : Fintype.card B = 16) (hD : D.card = 12)
    {c : B → ℝ} (hc : ∀ i, 0 ≤ c i) {d A : ℝ} (hd : 0 ≤ d)
    (b : B → ℝ) :
    ENNReal.ofReal (∏ i, c i) * volume (pool A d b D) =
      ENNReal.ofReal ((∏ i, c i * d * d) * boost) := by
  rw [pool_volume hB A hd b D hD, ← ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => hc i)]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,boost,mul_pow]
  ring

theorem initial (hB : Fintype.card B = 16) (hD : D.card = 12) (hd : 20 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (hr : 32*P.Δ ≤ P.R) (hv : ∀ i, v i ≠ 0) :
    amount P v ≤ (kernel v).real (chamber P 6 0 D) := by
  have h := below (Ω := chamber P 6 0 D) (c := fun i => rate P (v i))
    (A := fun _ => {z | |z.1| ≤ P.A + P.Δ ∧ |z.2| ≤ 32*P.Δ}) hv
    (fun _ => rate_nonneg _ _) (fun _ _ hz => falls hz.1 hz.2)
    (fun _ => by measurability)
    (fun ω hω i _ => inward hB (by linarith) hA ω hω i)
  have near := inside (D := D) (P := P) hB hD (by linarith) hr
  have lt := ((mul_le_mul_of_nonneg_left (measure_mono near) (bot_le)).trans h)
  rw [formula hB hD (fun _ => rate_nonneg _ _) (sub_nonneg.mpr hd) _] at lt
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp lt

private theorem ratio (hd : 6000000 ≤ P.Δ) {f v : ℝ} (hv : 0 ≤ v) :
    Real.exp (f - 1/100000) * v * (P.Δ+6) * (P.Δ+6) ≤
      Real.exp f * (v * (P.Δ-20) * (P.Δ-20)) := by
  have h1 := Real.add_one_le_exp (1/100000)
  have h2 : (P.Δ+6)^2 ≤ Real.exp (1/100000) * (P.Δ-20)^2 := by
    linarith only [hd,mul_le_mul_of_nonneg_right h1 (sq_nonneg (P.Δ-20)),
      mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ P.Δ)]
  rw [Real.exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.exp f * v)]

theorem transfer (hB : Fintype.card B = 16) (hD : D.card = 12) (hd : 6000000 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (hr : 32*P.Δ ≤ P.R) (hv : ∀ i, v i ≠ 0) (f : B → ℝ)
    (hh : ∀ i ∈ D, h i = 0) (hn : ∀ i, 0 ≤ h i)
    (hf : ∀ i, 2*(P.A+P.Δ)*(32*P.Δ+96+h i)+(32*P.Δ)^2-2*(h i)^2 ≤ 2*(v i:ℝ)*(f i - 1/100000)) :
    (kernel v).real (chamber P 0 h D) ≤ (∏ i, Real.exp (f i)) * (kernel v).real (chamber P 6 0 D) := by
  let c : B → ℝ := fun i => Real.exp (f i - 1/100000) * rate P (v i)
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (Real.exp_pos _).le (rate_nonneg _ _)
  have cmp := above (Ω := chamber P 0 h D) (A := fun i => {z | P.A + P.Δ - (32*P.Δ+96+h i) ≤ z.1 ∧
      h i ≤ P.A+P.Δ-z.1 ∧ h i ≤ z.2})
    hv hc (fun i _ hz => rises (hv i) (by linarith) hz.1 (hn i) hz.2.1 hz.2.2 (hf i))
    (fun _ => (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const (measurable_const.sub measurable_fst)).inter
      (measurableSet_le measurable_const measurable_snd)))
    (fun ω hω i _ => outward hB hh (by linarith) ω hω i)
  have lt := cmp.trans (mul_le_mul_of_nonneg_left (measure_mono (outside P hB hD hh)) (bot_le))
  rw [formula hB hD hc (by linarith : 0 ≤ P.Δ+6) _] at lt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (initial hB hD (by linarith) hA hr hv)
    (by positivity : 0 ≤ ∏ i, Real.exp (f i)))
  refine le_trans (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) lt) ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg
    (fun i _ => mul_nonneg (mul_nonneg (hc i) (by linarith)) (by linarith))) boost_nonneg)]
  rw [amount,← mul_assoc,← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun i _ => mul_nonneg (mul_nonneg (hc i) (by linarith)) (by linarith))
    (fun i _ => ratio hd (rate_nonneg P (v i)))) boost_nonneg

end ErdosWoods.Three.Simplex
