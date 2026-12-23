import Three.Refine.WideFees

/-!
# Recovering mass at the center of the box

At the present scale the denominator 8 in P.M38660.w029942 can be
replaced by 32/5. The gain 5/4 is raised to the sixteenth power.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ErdosWoods.Three.Refine.Wide
open w439130 w439130.w873140
open w357961.w560388.w779380 (w478944 w733344 w957165)
open Volume Volume.Two Ambient Threshold
open Box (Labels count)
open private w558828 w430921 w643849 from P.M38660

private theorem improved {v : ℝ≥0} {A Δ σ m d i : ℝ} (hσ : 0 < σ) (hi : 1 ≤ i)
    (w573381 : (v : ℝ) = i * σ ^ 2) (hA : A = m * σ) (hd : d = Δ / σ) (h80 : 1200 ≤ Δ)
    (w151939 : 192 * Δ ≤ σ) :
    Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (32 / 5 * i) ≤
      (Δ - 6) * gaussianPDFReal 0 v A * (Δ * gaussianPDFReal 0 v (2 * Δ)) := by
  have hg : ∀ u, gaussianPDFReal 0 v u =
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / (2 * v)) := fun u => by
    rw [gaussianPDFReal, sub_zero]
  have w491196 : (√(2 * Real.pi * v))⁻¹ * (√(2 * Real.pi * v))⁻¹ = (2 * Real.pi * (i * σ ^ 2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), w573381]
  have eA : Real.exp (-A ^ 2 / (2 * v)) = Real.exp (-m ^ 2 / (2 * i)) := by
    congr 1
    rw [w573381, hA]
    field_simp
  have ht := Real.add_one_le_exp (-(2 * Δ) ^ 2 / (2 * v))
  have w740289 : (2 * Δ) ^ 2 / (2 * v) ≤ 1 / 1000 := by
    rw [w573381, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 192 * Δ) w151939 2,
      mul_le_mul_of_nonneg_right hi (sq_nonneg σ)]
  have w238992 : 999 / 1000 ≤ Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    rw [neg_div] at ht ⊢
    linarith
  have key : 2 * Real.pi * Δ ≤ 32 / 5 * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) := by
    nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left w238992 (by linarith : (0 : ℝ) ≤ Δ - 6),
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith : (0 : ℝ) ≤ Δ)]
  rw [hg, hg, eA]
  calc Real.exp (-m ^ 2 / (2 * i)) * d ^ 2 / (32 / 5 * i)
      = Real.exp (-m ^ 2 / (2 * i)) * (Δ ^ 2 / (32 / 5 * i * σ ^ 2)) := by
        rw [hd]
        field_simp
    _ ≤ Real.exp (-m ^ 2 / (2 * i)) *
          (Δ * (Δ - 6) * Real.exp (-(2 * Δ) ^ 2 / (2 * v)) / (2 * Real.pi * (i * σ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left key
          (by positivity : (0 : ℝ) ≤ Δ * i * σ ^ 2)]
    _ = _ := by
        rw [div_eq_mul_inv _ (2 * Real.pi * (i * σ ^ 2)), ← w491196]
        ring_nf

theorem origin_bound {e : ℝ} {σ a : ℝ} {apertures : ℝ × ℝ}
    (h : Admissible (Fintype.card Labels) 2 a e σ True apertures) :
    let P := parameters (Fintype.card Labels) 2 a e σ apertures
    (5/4)^16 * (4 * quarter depth 2 a e apertures) ≤ Box.origin P σ ∧
      (w733344 (w957165 depth) (σ^2)).real {ω | ∃ β : Labels, P.R ≤ (ω β).2} ≤ 1/σ := by
  intro P
  obtain ⟨_,_,_,_,far⟩ := gaussian bounds Axis depth 2 a e σ P depth_le h rfl
  refine ⟨?_,far⟩
  have g := h.geometry
  change Geometry _ _ _ _ P at g
  obtain ⟨hΔ,b,_,c,d,_,large,_⟩ := g
  rw [count] at hΔ large
  norm_num at hΔ large
  have hσ : 0 < σ := by linarith only [large]
  have hd : 1200 ≤ P.Δ := by linarith only [hΔ]
  have hr : 2*P.Δ ≤ P.R := by
    change 2*P.Δ ≤ σ^2
    nlinarith only [b,c,large]
  have ha : P.Δ ≤ P.A := by linarith
  unfold Box.origin
  rw [w430921 P (fun _ y => P.Δ+6 ≤ y ∧ y < 2*P.Δ),w643849]
  let f := fun β : Labels => Real.exp (-(((2:ℕ):ℝ)*a)^2/(2*(β.1.2+1))) *
    radius (Fintype.card Labels) 2 a e apertures ^ 2 / (8*(β.1.2+1))
  have price : (5/4)^16 * (4 * quarter depth 2 a e apertures) =
      ∏ β, (5/4) * f β := by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,count]
    unfold quarter f
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  rw [price]
  refine Finset.prod_le_prod₀ (fun β _ => by unfold f;positivity) fun β _ => ?_
  let i : ℝ := (w957165 depth β:ℝ)+1
  let v : ℝ≥0 := (i*σ^2).toNNReal
  have hi : 1 ≤ i := by unfold i; simp
  have hip : 0 < i := by linarith
  have eq : (v:ℝ) = i*σ^2 := Real.coe_toNNReal _ (by positivity)
  have hv : v ≠ 0 := (NNReal.coe_pos.mp (by rw [eq]; positivity : 0 < (v:ℝ))).ne'
  let r := radius (Fintype.card Labels) 2 a e apertures
  have hr' : r = P.Δ / σ := by change r = r * σ / σ;field_simp
  have cost := improved hσ hi eq (show P.A = ((2:ℕ):ℝ)*a*σ from rfl) hr' hd (by linarith)
  have integral := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1
    (w558828 hv (R := P.R) (by linarith only [hd]) ha hr)
  refine le_trans ?_ (cost.trans integral)
  change 5/4*(Real.exp (-(((2:ℕ):ℝ)*a)^2/(2*i)) * r^2 / (8*i)) ≤ _
  apply le_of_eq
  ring_nf

theorem mass_bounds {σ : ℝ} (h : m ≤ σ) :
    (5/4)^16 * (4 * quarter depth 2 a e apertures) ≤ home σ ∧ outlier σ ≤ 1/σ :=
  origin_bound (admissible σ h)

end ErdosWoods.Three.Refine.Wide
