import P.M86419

/-!
# Exact residual distribution for the one-coordinate test

The final step in Project 11, P.M04207 and P.M86419, replaces the
conditional Gaussian by its moment-generating-function bound with
variance 2κ. Instead, keep the residual law. Projection of the tested
linear form onto the two coordinate axes leaves variance 2κj/(j+1).
At depths 0 and 1 these are respectively 0 and κ.
-/

set_option autoImplicit false
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052 w357961.w903466 w357961.w080701 w357961.w560388
open w357961.w560388.w779380
open w357961.w560388.w779380.w049257
open private w821863 w011955 w151097 w860880 w348238 w867545 w748880 w548846
  w702596 w143153 w523688 w430833 w570769 w788938 from P.M86419

def residual (j : ℕ) (κ s : ℝ) : ℝ :=
  (gaussianReal 0 (2*κ*(j/(j+1))).toNNReal).real (Set.Ici s)

def Exact {p : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w646443 p)}
    {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {κ : ℝ}
    (X : v868193 p Ω j κ) : Prop :=
  ∀ β (A : Set (v080436 σ)) (c s : ℝ), MeasurableSet A →
    (∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β+1) + s ≤ c) →
    w553964 (X.C.cell A ⊓ X.Ξ β c) ≤ residual (j β) κ s * X.C.ν.real A

private theorem project {J : Type} [Fintype J] (μ : Measure ((J → ℝ) × ℝ)) [IsProbabilityMeasure μ] {v r : J → ℝ} {N : ℝ}
    (w573381 : ∀ i, 0 ≤ v i) (hN : ∑ i, r i ^ 2 * v i ≤ N)
    (law : ∀ (c : J → ℝ) (b : ℝ), μ.map (fun q => ∑ i, c i * q.1 i + b * q.2) =
      gaussianReal 0 (∑ i, c i ^ 2 * v i + 2 * b * ∑ i, c i * (r i * v i) + b ^ 2 * N).toNNReal)
    {A : Set (J → ℝ)} (hA : MeasurableSet A) {a s : ℝ} (h : ∀ q ∈ A, ∑ i, r i * q i + s ≤ a) :
    μ.real (A ×ˢ Set.Ici a) ≤ (gaussianReal 0 (N - ∑ i, r i ^ 2 * v i).toNNReal).real (Set.Ici s) * (μ.map Prod.fst).real A := by
  have sub : A ×ˢ Set.Ici a ⊆ (fun q : (J → ℝ) × ℝ => (q.1, q.2 - ∑ i, r i * q.1 i)) ⁻¹' (A ×ˢ Set.Ici s) :=
    fun q hq => ⟨hq.1, le_sub_iff_add_le'.2 ((h _ hq.1).trans hq.2)⟩
  refine (measureReal_mono sub).trans ?_
  rw [← map_measureReal_apply (by fun_prop) (hA.prod measurableSet_Ici), w436136 μ w573381 hN law, measureReal_prod_prod,
    mul_comm]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ}
  {ζ : w075803.w745122 W n} {κ : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)} (d : w704127 ζ κ j E)

private theorem exact_tail (β : σ) (A : Set (v080436 σ)) (c s : ℝ) (hA : MeasurableSet A)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    w553964 (d.C.cell A ⊓ (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c) ≤
      residual (j β) κ s * d.C.ν.real A := by
  obtain ⟨f, hf, w499190⟩ := w011955 d
  obtain ⟨μ, _, fst, w263609, law⟩ :=
    w686169 (w821863 d) hf w499190 (w867545 d β) (w151097 d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have w348245 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have tail := project μ (v := fun q => (j q.1 + 1) * κ) (r := w748880 j β)
    (N := (4 * j β + 2) * κ) (fun q => by positivity)
    (by rw [w523688]; nlinarith [w348245.1])
    (fun c b => by simpa only [w860880 d, w702596 d, w143153 d, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← pow_two] using law c b)
    hA' (a := c) (s := s) fun x hx => by rw [w548846]; exact h _ hx
  rw [w263609 _ _ hA', fst, show (w821863 d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (w821863 d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back, w523688, sub_sub_cancel] at tail
  rw [w348238 d]
  exact tail

theorem exact_chart :
    ∃ X : v868193 p W.M j κ, X.tow207321 = d.w281695 ∧ Exact X :=
  ⟨{ d.w281695 with
    Ξ := fun β c => (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c
    w990904 := w430833 d
    inf_le := w570769 d
    tail := fun β A c s hA hs h => w788938 d β A c s hA hs h }, rfl, exact_tail d⟩

end ErdosWoods.Three.Volume
