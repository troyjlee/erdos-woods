import Three.Residue.MinorMove
import Three.Residue.MeshBox

/-!
# Tapered interpolation step

The missing copies in the order estimate increase the common rescaling
by k/(k−4) at each interpolation. Keep this factor outside the
interpolation operator, which need not be homogeneous.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Residue
open w357961 w357961.w080701 w903466 v767560 w894829
open w439130.E.w999802
open w357961.w080701.w849039

def after (k : ℕ) (M : ℝ≥0) : ℝ≥0 := (M/((k:ℝ≥0)-4))*k

section
variable {U : Type} [MetricSpace U] [w903466 U] [v767560 U] {M : ℝ≥0} (hM : 1 ≤ M)
  {k : ℕ} (hk : 6 ≤ k) {B : ℝ} (hB : 0 < B) {δ : ℝ}
include hM

theorem before_le (a b y : U)
    (h : dist (a ⊞₂ M • y) (b ⊞₂ M • y) ≤ (M:ℝ)*δ) :
    dist (M⁻¹ • a ⊞₂ y) (M⁻¹ • b ⊞₂ y) ≤ δ := by
  have hm := lt_of_lt_of_le zero_lt_one hM
  have bound := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg M⁻¹)
  rw [←w903466.v039638,w658576,w658576,inv_smul_smul₀ hm.ne',←mul_assoc,NNReal.coe_inv,
    inv_mul_cancel₀ (NNReal.coe_pos.mpr hm).ne',one_mul] at bound
  exact bound

include hk in
theorem after_le (a b y : U)
    (h : dist (((k:ℝ≥0)-4) • M⁻¹ • a ⊞₂ y) (((k:ℝ≥0)-4) • M⁻¹ • b ⊞₂ y) ≤ (k:ℝ)*δ) :
    dist (a ⊞₂ after k M • (k:ℝ≥0)⁻¹ • y) (b ⊞₂ after k M • (k:ℝ≥0)⁻¹ • y) ≤ (after k M:ℝ)*δ := by
  have hm := lt_of_lt_of_le zero_lt_one hM
  have k₄ : (4:ℝ≥0) < k := by exact_mod_cast (by omega : 4 < k)
  have km := tsub_pos_of_lt k₄
  have kp := lt_trans (show (0:ℝ≥0) < 4 by norm_num) k₄
  let r := M/((k:ℝ≥0)-4)
  have ident : r*((k:ℝ≥0)-4) = M := div_mul_cancel₀ M km.ne'
  have bound := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg r)
  rw [←w903466.v039638,w658576,w658576,smul_smul r _ _,ident,
    smul_smul r _ _, ident,smul_inv_smul₀ hm.ne',smul_inv_smul₀ hm.ne',←mul_assoc] at bound
  have e : after k M * (k:ℝ≥0)⁻¹ = r := mul_inv_cancel_right₀ kp.ne' _
  rw [smul_smul, e]
  simpa only [after,NNReal.coe_mul,NNReal.coe_natCast] using bound
end

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]
  {k : ℕ} {l θ R M : ℝ≥0} {t J η δ B : ℝ} {D : v873289 W} (L : w057328 D η l)
  {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 2 q) {I : Finset v642603} {u : W.M.F}
  (i : Fin 2) (v : Fin k → ℕ)
theorem move (hB : 0 < B) (hs : slack l J B) (hN : w626514 p 2 l θ R t J)
    (hP : w080701.w478944 p η l) (hq : ∀ i < 2, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (w423175 : ∀ i, 2 ≤ q i) (hI : ∀ i ≤ 2, c.name i ∈ I)
    (hu : v050344 (w886509 I) u) (hM : 1 ≤ M) (h₂ : M ≤ 2)
    (hA : w652623 L c I (M*δ) (M • u))
    (hk : 6 ≤ k) (w573381 : ∀ a, (v a : ℝ) ≤ J ^ 40)
    (hinj : Function.Injective fun a => (v a : ZMod p)) (hn : ∀ a, (v a : ZMod p) ≠ 0) :
    let Y := (k : ℝ≥0)⁻¹ • w512847 p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0
    v050344 (w886509 I) Y ∧ w652623 L c I ((after k M:ℝ) * (δ + 2/B)) (after k M • Y) := by
  intro Y
  have w137395 : BoxShift B := box_shift hB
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
  have hf : w704569 (fun ω (a : Fin 3) => w398963 (p ^ 2) (w136914 (c.X a)) ω) (w886509 I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [w398963, w136914, v887503.X, v724479, w886509] at h ⊢
    rw [h]
  have s0 : w927146 E' i 0 = E := by
    funext ω a
    simp [w927146, w104952]
  have w906271 : w927146 (fun ω a => E' ω a + w398963 (p ^ 2) (w136914 (c.X a)) ω) i 0 =
      fun ω a => E ω a + w398963 (p ^ 2) (w136914 (c.X a)) ω := by
    funext ω a
    simp [w927146, w104952]

  have mk : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have ha : (1:ℝ)/2 ≤ M⁻¹ := by
    rw [NNReal.coe_inv]
    have hm : (M:ℝ) ≤ 2 := by exact_mod_cast h₂
    rw [le_inv_comm₀ (by norm_num) (NNReal.coe_pos.mpr mk)]
    simpa using hm
  have side := Table.shear L hP hk w860387
    (by intro a; simpa using hn a) M⁻¹ ha (inv_le_one_of_one_le₀ hM) i
  have test := side.transfer w860387 hf label (δ:=δ+2/B) (fun F hF hI' a => by
    have base := w137395 L c i (v a) hs hN hP hq w423175 hI
      (w979112 hu M) hA (w573381 a) hF hI'
    rw [smul_comm ((c.box i).g _) M u] at base
    apply before_le hM
    have one : (1:ℝ) ≤ M := by exact_mod_cast hM
    rw [mul_add]
    refine base.trans (add_le_add le_rfl ?_)
    calc 1/(2*B) ≤ 2/B := by field_simp; norm_num
      _ ≤ (M:ℝ) * (2/B) := le_mul_of_one_le_left (by positivity) one) E' w745764 hi'
  have shifted : w927146 (fun ω => E' ω + fun a : Fin 3 => w398963 (p ^ 2) (w136914 (c.X a)) ω) i 0 =
      fun ω a => E ω a + w398963 (p ^ 2) (w136914 (c.X a)) ω := w906271
  simp only [Table.strand,shifted,s0] at test
  exact after_le hM hk _ _ _ test

end ErdosWoods.Three.Residue
