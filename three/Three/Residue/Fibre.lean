import Three.Residue.ShortTransport
import Three.Residue.ExtensionLog
import P.M97899
import P.M87242
import P.M91840
import P.M93263
import P.M32704

/-!
# The normalized fibre

Reproduce M97899's prime-place bound with an exact normalization
of both the height and the range.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open v645675 w439130.E.w969710
open w439130.E.w999802 (w875686)
namespace Window
variable [v080436] {s : Sc} (win : Window s)
  {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include win

include hA
open w503505

theorem fibre {j Q : ℕ}
    {𝒮 : w181769.w889322 A 2 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
    (U : w181769.v232698 d 𝒮 j (shortCount (v594492 s) + 2) 1 ε₁ ε₂ D₁ D₂)
    (w204204 : ∀ p, w875686 (𝒮 p)) (hj : j < 2) (hQ : 1 ≤ Q) (w463900 : Real.log Q ≤ 2 * s.J)
    (he₁ : ε₁ ≤ w485201 s 4) (he₂ : ε₂ ≤ w485201 s 4) (w731726 : D₁ ≤ s.J ^ 2 / 2)
    (w027689 : D₂ ≤ s.J ^ 2 / 2) :
    ∃ w, IsRat d w (32 * v594492 s) (D₁ + D₂ + slopeCost s * Real.log Q + overhead s) ∧
      w953472 (ε₁ + ε₂ + 3 * s.w109547 1) fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105
        ((𝒮 p).T.w950745 j 1 (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * shortTolerance (v594492 s) := by
  have w286316 : ShortTransport := shortTransport shortDual w775235 w164158 v094498 (w935276 w154976)
  obtain ⟨h, w775088, good⟩ := win.grid hA U hj hQ w463900 he₁ he₂ w731726 w027689
  unfold factor at w775088
  have ht := win.big
  have hl : v594492 s ^ 20 ≤ s.lam := win.room (by decide)
  have w239942 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (v066965 s) s.lam := w011046 (by linarith) (by linarith)
  have w944431 : (2 : ℝ) ≤ shortSum (v594492 s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + shortCount (v594492 s) / 2)
  have w262360 : (0 : ℝ) < lo (v066965 s) s.lam := by linarith
  have w762939 : 1 ≤ (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam := by nlinarith
  have coe : (((shortSum (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le]
  have w713276 : shortSum (v594492 s) * w170394 (v066965 s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, w170394, Real.coe_toNNReal _ w262360.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(shortSum (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • h,
    (w775088.smul hA (shortSum (v594492 s) * w170394 (v066965 s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_cancel_left₀ (by linarith)]
  · rw [coe, inv_mul_cancel_left₀ (by linarith)]
  · have tr := w286316 (𝒮 p) (Q : ℤ) (win.valid p) (w204204 p) hj (U.w405995 p)
    have w404670 : shortSum (v594492 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at w944431
      linarith
    set Z := w512847 p.1 (v272779 (shortCount (v594492 s) + 2)) (fun v => v467792 v • U.x p v) Q
    set b := (𝒮 p).T.w950745 j 1 (v642264 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : shortSum (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (shortSum (v594492 s) * w170394 (v066965 s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).v133105 b = (shortSum (v594492 s) * w170394 (v066965 s) s.lam)⁻¹ • (𝒮 p).v133105 ((shortSum (v594492 s) * w170394 (v066965 s) s.lam) • b) := by
      rw [w379801.w460046, smul_smul, inv_mul_cancel₀ w713276, one_smul]
    have d2 : dist ((𝒮 p).v133105 Z) ((𝒮 p).v133105 ((shortSum (v594492 s) * w170394 (v066965 s) s.lam) • b)) ≤
        shortSum (v594492 s) * (3 * lo (v066965 s) s.lam * (shortTolerance (v594492 s) + (v594492 s)⁻¹ ^ 6)) := by
      rw [← e0, w379801.w739804]
      calc dist Z _ = dist (shortSum (v594492 s) • (shortSum (v594492 s))⁻¹ • Z) (shortSum (v594492 s) • v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ w404670, one_smul]
        _ = shortSum (v594492 s) * dist ((shortSum (v594492 s))⁻¹ • Z) (v532100 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := w903466.v039638 _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := shortTolerance_cap ht hl
    have w985724 : v066965 s = (v594492 s)⁻¹ ^ 2 := rfl
    rw [← w985724] at key
    rw [v746865.w817772, e1, w903466.v039638, coe]
    have w881442 := dist_triangle (A.w420401 p.1 h) ((𝒮 p).v133105 Z) ((𝒮 p).v133105 ((shortSum (v594492 s) * w170394 (v066965 s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have w428469 : 14 = lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam) := by field_simp
    have w735590 : (0 : ℝ) < shortSum (v594492 s) := by linarith
    have hsum : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) + shortSum (v594492 s) * (3 * lo (v066965 s) s.lam * (shortTolerance (v594492 s) + (v594492 s)⁻¹ ^ 6)) ≤
        (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam * (ε₁ + ε₂ + 7 / 2 * shortTolerance (v594492 s)) := by
      have hp' : dist (A.w420401 p.1 h) ((𝒮 p).v133105 Z) ≤ shortSum (v594492 s) * (lo (v066965 s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [w428469] at hp'
      have : (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam * (14 / lo (v066965 s) s.lam + 3 * (v594492 s)⁻¹ ^ 6) ≤
          (shortSum (v594492 s) : ℝ) * lo (v066965 s) s.lam * (shortTolerance (v594492 s) / 2) := by gcongr
      nlinarith
    linarith

end Window
end ErdosWoods.Three.Residue
