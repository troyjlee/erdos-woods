import P.M31764

/-!
# Comparing a joint Gaussian with constant density

Only the coordinatewise bounds on the support are needed. The set being
measured need not be a product.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Simplex

variable {I X : Type} [Fintype I] [MeasurableSpace X]

theorem product_le {μ ν : I → Measure X} [∀ i, SigmaFinite (μ i)] (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  have aux : (Measure.pi μ).toOuterMeasure ≤ OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    rw [OuterMeasure.le_pi]
    intro s _
    change Measure.pi μ _ ≤ ∏ i, ν i (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ => h i _
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.pi_def ν, toMeasure_apply _ _ hs]
  exact aux s

theorem product_cost (μ : I → Measure X) [∀ i, SigmaFinite (μ i)] (c : I → ℝ) :
    Measure.pi (fun i => (c i).toNNReal • μ i) = (∏ i, (c i).toNNReal) • Measure.pi μ := by
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply,Measure.pi_pi,ENNReal.smul_def, ENNReal.ofNNReal_finsetProd,
    smul_eq_mul,Finset.prod_mul_distrib]

def density (v : ℝ≥0) (z : ℝ × ℝ) :=
  gaussianPDFReal 0 v z.1 * gaussianPDFReal 0 v z.2

def gaussian (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 v).prod (gaussianReal 0 v)

instance (v : ℝ≥0) : IsProbabilityMeasure (gaussian v) := by
  unfold gaussian
  infer_instance

theorem integral_density {v : ℝ≥0} (hv : v ≠ 0) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    gaussian v s = ∫⁻ z in s, ENNReal.ofReal (density v z) := by
  unfold gaussian
  rw [gaussianReal_of_var_ne_zero 0 hv, prod_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _),withDensity_apply _ hs]
  simp only [gaussianPDF,density,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

variable {v : I → ℝ≥0} {A : I → Set (ℝ × ℝ)} {c : I → ℝ}
  {Ω : Set (I → ℝ × ℝ)}

theorem below (hv : ∀ i, v i ≠ 0) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, ∀ z ∈ A i, c i ≤ density (v i) z)
    (hA : ∀ i, MeasurableSet (A i)) (hs : Ω ⊆ Set.univ.pi A) :
    ENNReal.ofReal (∏ i, c i) * volume Ω ≤ Measure.pi (fun i => gaussian (v i)) Ω := by
  have comp : ∀ i, (c i).toNNReal • (volume.restrict (A i)) ≤
      (gaussian (v i)).restrict (A i) := by
    intro i
    refine Measure.le_iff.mpr fun s hm => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hm, Measure.restrict_apply hm,
      integral_density (hv i) (hm.inter (hA i))]
    change ENNReal.ofReal (c i) * volume (s ∩ A i) ≤ _
    rw [← setLIntegral_const]
    exact setLIntegral_mono' (hm.inter (hA i)) fun x hx => ENNReal.ofReal_le_ofReal (h i x hx.2)
  have d := product_le comp Ω
  rw [product_cost, ← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi,
    Measure.smul_apply,Measure.restrict_apply' (MeasurableSet.univ_pi hA),
    Measure.restrict_apply' (MeasurableSet.univ_pi hA), Set.inter_eq_self_of_subset_left hs] at d
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hc i)]
  simp only [ENNReal.smul_def,ENNReal.ofNNReal_finsetProd,smul_eq_mul] at d
  exact d

theorem above (hv : ∀ i, v i ≠ 0) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, ∀ z ∈ A i, density (v i) z ≤ c i)
    (hA : ∀ i, MeasurableSet (A i)) (hs : Ω ⊆ Set.univ.pi A) :
    Measure.pi (fun i => gaussian (v i)) Ω ≤ ENNReal.ofReal (∏ i, c i) * volume Ω := by
  have comp : ∀ i, (gaussian (v i)).restrict (A i) ≤
      (c i).toNNReal • (volume.restrict (A i)) := by
    intro i
    refine Measure.le_iff.mpr fun s hm => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hm, Measure.restrict_apply hm,
      integral_density (hv i) (hm.inter (hA i))]
    change _ ≤ ENNReal.ofReal (c i) * volume (s ∩ A i)
    rw [← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (h i x hx.2)
  have d := product_le comp Ω
  rw [product_cost, ← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi,
    Measure.smul_apply,Measure.restrict_apply' (MeasurableSet.univ_pi hA),
    Measure.restrict_apply' (MeasurableSet.univ_pi hA), Set.inter_eq_self_of_subset_left hs] at d
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hc i)]
  simp only [ENNReal.smul_def,ENNReal.ofNNReal_finsetProd,smul_eq_mul] at d
  exact d

end ErdosWoods.Three.Simplex
