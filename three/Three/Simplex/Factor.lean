import Three.Simplex.Planes

/-! # Gaussian chamber mass and cost of a translation -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex
open w357961.w560388.w779380 (w478944 v080436)

variable {B : Type} [Fintype B] {P : w478944} {h : B → ℝ} {v : B → ℝ≥0}

def boost : ℝ := 16^16/(Nat.factorial 16:ℝ)

theorem boost_pos : 0 < boost := by unfold boost; positivity

abbrev kernel (v : B → ℝ≥0) := Measure.pi fun i => gaussian (v i)

def amount (P : w478944) (v : B → ℝ≥0) : ℝ :=
  (∏ i, rate P (v i) * P.Δ * (P.Δ - 6)) * boost

private theorem formula (hB : Fintype.card B = 16) {Ω : Set (v080436 B)}
    {c : B → ℝ} (hc : ∀ i, 0 ≤ c i) {δ d A : ℝ} (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (b : B → ℝ) (eq : Ω = strip A δ (Fintype.card B * d) b) :
    ENNReal.ofReal (∏ i, c i) * volume Ω =
      ENNReal.ofReal ((∏ i, c i * δ * d) * boost) := by
  rw [eq, strip_volume _ _ _ _ hδ (by positivity), ← ENNReal.ofReal_mul
    (Finset.prod_nonneg fun i _ => hc i)]
  congr 1
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,hB,boost]
  push_cast
  ring

theorem initial (hB : Fintype.card B = 16) (hd : 6 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (hr : 17*P.Δ ≤ P.R) (hv : ∀ i, v i ≠ 0) :
    amount P v ≤ (kernel v).real (chamber P 6 0) := by
  have hδ : 0 ≤ P.Δ := by linarith
  have h := below (Ω := chamber P 6 0) (c := fun i => rate P (v i))
    (A := fun _ => {z | |z.1| ≤ P.A ∧ |z.2| ≤ 17*P.Δ}) hv
    (fun _ => rate_nonneg _ _) (fun _ _ hz => falls hz.1 hz.2)
    (fun _ => by measurability)
    (fun ω hω i _ => inward hB hd hA ω hω i)
  have near := inside (P := P) hB hr
  have lt := ((mul_le_mul_of_nonneg_left (measure_mono near) (bot_le)).trans h)
  rw [formula hB (fun _ => rate_nonneg _ _) hδ (sub_nonneg.mpr hd) _ rfl] at lt
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp lt

private theorem ratio (hd : 2400000 ≤ P.Δ) {f v : ℝ} (hv : 0 ≤ v) :
    Real.exp (f - 1/100000) * v * P.Δ * (P.Δ+6) ≤
      Real.exp f * (v * P.Δ * (P.Δ-6)) := by
  have h1 := Real.add_one_le_exp (1/100000)
  have h2 : (P.Δ+6) ≤ Real.exp (1/100000) * (P.Δ-6) := by
    linarith only [hd,mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ P.Δ-6)]
  have hδ : 0 ≤ P.Δ := by linarith
  rw [Real.exp_sub,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ Real.exp f * v * P.Δ)]

theorem transfer (hB : Fintype.card B = 16) (hd : 2400000 ≤ P.Δ) (hA : 16*P.Δ ≤ P.A)
    (hr : 17*P.Δ ≤ P.R) (hv : ∀ i, v i ≠ 0) (f : B → ℝ)
    (hf : ∀ i, 2*P.A*(16*P.Δ+96+h i)+(17*P.Δ)^2 ≤ 2*(v i:ℝ)*(f i - 1/100000)) :
    (kernel v).real (chamber P 0 h) ≤ (∏ i, Real.exp (f i)) * (kernel v).real (chamber P 6 0) := by
  have hδ : 0 ≤ P.Δ := by linarith
  let c : B → ℝ := fun i => Real.exp (f i - 1/100000) * rate P (v i)
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (Real.exp_pos _).le (rate_nonneg _ _)
  have cmp := above (Ω := chamber P 0 h) (A := fun i => {z | P.A - (16*P.Δ+96+h i) ≤ z.1})
    hv hc (fun i _ hz => rises (hv i) (by linarith) hz (hf i))
    (fun _ => measurableSet_le measurable_const measurable_fst)
    (fun ω hω i _ => outward hB ω hω i)
  have lt := cmp.trans (mul_le_mul_of_nonneg_left (measure_mono (outside P h)) (bot_le))
  rw [formula hB hc hδ (by linarith : 0 ≤ P.Δ+6) _ rfl] at lt
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (initial hB (by linarith) hA hr hv)
    (by positivity : 0 ≤ ∏ i, Real.exp (f i)))
  refine le_trans (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) lt) ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (Finset.prod_nonneg
    (fun i _ => mul_nonneg (mul_nonneg (hc i) hδ) (by linarith))) boost_pos.le)]
  rw [amount,← mul_assoc,← Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun i _ => mul_nonneg (mul_nonneg (hc i) hδ) (by linarith))
    (fun i _ => ratio hd (rate_nonneg P (v i)))) boost_pos.le

end ErdosWoods.Three.Simplex
