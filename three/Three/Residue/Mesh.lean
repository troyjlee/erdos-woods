import Three.Residue.MeshBox
import P.M98521

set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

theorem long_step {B : ℝ} (hB : 0 < B) : LongStep B := by
  have w294333 : SideStep B := side_step hB w919462 w856468 w203391
  have w137395 : BoxShift B := box_shift hB
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hs hN hP hq w423175 hη hI hu hA hk hlk w573381 hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.w076362 i).1]
      exact hI i (by omega)
    · rw [(c.w076362 i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, v050344 (w886509 I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).w876644 (v a)).mono hsub).v308409).2 ω ω' e
  have w860387 : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have w982931 : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    w860387 ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨w979112 (w118409 w982931 label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', w745764, hi', w104952⟩ := w548929.w454789 hE hi
  have hf : w704569 (fun ω (a : Fin (n + 1)) => w398963 (p ^ n) (w136914 (c.X a)) ω) (w886509 I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [w398963, w136914, v887503.X, v724479, w886509] at h ⊢
    rw [h]
  have w005286 : w369767 (fun ω a => E' ω a + w398963 (p ^ n) (w136914 (c.X a)) ω) := (w181844.shift w745764 hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + w398963 (p ^ n) (w136914 (c.X a)) ω) (w886509 I) := (w181844.shift w745764 hi' hf).2
  have s0 : w927146 E' i 0 = E := by
    funext ω a
    simp [w927146, w104952]
  have w906271 : w927146 (fun ω a => E' ω a + w398963 (p ^ n) (w136914 (c.X a)) ω) i 0 =
      fun ω a => E ω a + w398963 (p ^ n) (w136914 (c.X a)) ω := by
    funext ω a
    simp [w927146, w104952]
  have ht : 0 < t := by linarith [hN.w536605.2.1]
  have one := w294333 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    w860387 w745764 hi' label
  have two := w294333 L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    w860387 w005286 hi'' label
  rw [s0] at one
  rw [w906271] at two
  have w994276 := w511303 p w982931
    (fun a => w078492 L n (w927146 (fun ω a => E' ω a + w398963 (p ^ n) (w136914 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => w078492 L n (w927146 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / (2*B)) fun a _ =>
    w137395 L c i (v a) hs hN hP hq w423175 hI hu hA (w573381 a) w745764 hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have w532320 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • w512847 p (fun a => (v a : ℤ)) (fun a =>
        w078492 L n (w927146 (fun ω a => E' ω a + w398963 (p ^ n) (w136914 (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • w512847 p (fun a => (v a : ℤ)) (fun a =>
        w078492 L n (w927146 E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / (2*B) := by
    rw [w903466.v039638, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ w532320]
    exact w994276.trans sum
  have h2t : 2 / (t*B) ≤ 1 / (2*B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hN.w536605.2.1 hB.le]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / (t*B) + (δ + 1 / (2*B)) + 2 / (t*B) := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2/B := by
      have : 2/B = 4*(1/(2*B)) := by field_simp; ring
      linarith [show 0 < 1/(2*B) by positivity]

end ErdosWoods.Three.Residue
