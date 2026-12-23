import Three.Residue.BoxSizes
import Three.Residue.TripleProject
import P.M98521

/-!
# Combining two observations in a single box

Rounding, interpolation and the two projections are performed
in that order. The range condition leaves room for all three
inputs. The last local comparisons are those of P.M71915.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open w357961.w080701.w849039 w971726

set_option maxHeartbeats 1800000 in
theorem Window.paired [v080436] {s : Sc} (adm : Window s)
    {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
    {𝒮 : w181769.w889322 A 2 10 s} {k j : ℕ} {U : ℝ}
    (hlo : 1 ≤ U) (hU : U * stageWidth s ≤ shortWidth s)
    (lim : 10^6 * U ≤ v594492 s^21) (B : Box (s.v115716 2 10 k) (s.v115716 2 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, w583508 (𝒮 p).W (j + 1)} {y' : ∀ p, w583508 (𝒮 p).W j} : 2 ≤ k → k ≤ 2 * 2 + 50 → j < 2 → θ ≤ 2 * s.lam → IsRat d v R D → IsRat d v' R D →
  16 * R ≤ U * stageWidth s → 3 * D ≤ s.J^2/10 → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) → (∀ p, w122050 θ (y p) (y' p) (y₄ p)) →
  w181769.w076961 𝒮 ς e v (fun p => (y p).up 2) (w136914 B.X) → w181769.w076961 𝒮 ς e v' (fun p => (y' p).up 2) (w136914 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * v594492 s ^ 2) (6 * D + 2 * (U * fund s)) ∧
    (∀ p, v050344 B.w864864 (b p)) ∧ w953472 (2 * ς + s.w109547 1) fun p => dist (A.w420401 p.1 u) ((𝒮 p).v133105 (b p)) ≤ 7 * e ∧
      (∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ 2), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.w864864) ω) ≤ s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up 2 E) ≤ 12 * e := by
  intro hk hk' hj hθ w573381 hv' hR hD he heqv w469651 hX hY
  have w400991 : w544833 := w200545
  have w240814 : w682060 := w368183
  have hl := adm.scale
  have ht := adm.one
  have w513829 := adm.large
  have w023496 := adm.at_least_seven
  have w260096 := adm.step_size
  have w463900 := adm.size_log
  have hjn : j + 1 ≤ 2 := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by linarith only [w513829]
  have sz : ∀ p : w353565 10 s.J, w991617 s (((p.1 : ℕ)) ^ 2) (s.v115716 2 10 k) (s.v115716 2 10 1) := fun p => adm.box_sizes p le_rfl (by omega)
  have two := Sc.w361384 s 2 10 k
  have w352388 := Sc.w361384 s 2 10 1
  have uXY := B.w405995 two w352388
  have hat : ∀ p : w353565 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).w147666]
  have mono : Monotone fun i => (s.v115716 2 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := w260096 i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.v115716 2 10 i).cast_nonneg (α := ℝ)]
  have w823810 : 0 ≤ Real.log (w439130.E.w999802.size 2 s 0) := Real.log_nonneg (by exact_mod_cast (Sc.w361384 s 2 10 _).trans' one_le_two)
  have w536605 : Real.log (s.v115716 2 10 k) + Real.log (s.v115716 2 10 1) ≤ v594492 s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.v115716 2 10 k; exact_mod_cast (show 0 < s.v115716 2 10 k by omega)) (mono (show k ≤ 3 * 2 + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.v115716 2 10 1; exact_mod_cast (show 0 < s.v115716 2 10 1 by omega)) (mono (show 1 ≤ 3 * 2 + 51 - 0 by omega))
    have : (1 : ℝ) ≤ 2 := by norm_num
    nlinarith
  have w481399 : ∀ p : w353565 10 s.J, ∃ a : (𝒮 p).W.M.F, v050344 B.X a ∧ ((∀ E, w648824 s E (w136914 B.X) →
      dist (A.w420401 p.1 v) ((𝒮 p).v133105 ((y p).up 2 E)) ≤ e) → dist (A.w420401 p.1 v) ((𝒮 p).v133105 a) ≤ e) := fun p => by
    obtain ⟨E₀, w636585, hpr⟩ := (sz p).w104601 B.X uXY.v206528
    exact w443307 w240814 (𝒮 p) uXY.v206528 hjn (heqv p).1 ⟨w636585, hpr.trans (by linarith [(sz p).share, (sz p).w147666])⟩ _ e
  have w433060 : ∀ p : w353565 10 s.J, ∃ a : (𝒮 p).W.M.F, v050344 B.Y a ∧ ((∀ E, w648824 s E (w136914 B.Y) →
      dist (A.w420401 p.1 v') ((𝒮 p).v133105 ((y' p).up 2 E)) ≤ e) → dist (A.w420401 p.1 v') ((𝒮 p).v133105 a) ≤ e) := fun p => by
    obtain ⟨E₀, w636585, hpr⟩ := (sz p).w011594 B.Y uXY.snd
    exact w443307 w240814 (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨w636585, hpr.trans (by linarith [(sz p).share, (sz p).w147666])⟩ _ e
  choose a fa w173738 using w481399
  choose a' fa' na' using w433060
  have w001209 : ∀ p, v050344 (v908891 B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    w005887 ((fa p).mono (w181844.w918754 _ _)) ((fa' p).mono (w181844.w240671 _ _))
  have j2 := adm.height_bound
  have w : 10^6 ≤ U * stageWidth s := by
    have b := le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 2).trans adm.stage_pos) hlo
    linarith only [adm.stage_floor,adm.product_floor,b]
  have cost := adm.cost_small
  have sq : 10 * s.J ≤ s.J ^ 2 := by nlinarith only [show 10 ≤ s.J by linarith only [adm.big,adm.size.tJ]]
  have six := adm.gap (show 3 ≤ v594492 s by linarith only [adm.big,adm.tl]) (show 2 < 3 by decide)
  have pay : 1000 * (U * credit s) ≤ U * fund s := by unfold fund; exact le_of_eq (by ring)
  have inc := le_mul_of_one_le_left adm.credit_pos.le hlo
  have room := adm.close_radius
  obtain ⟨z, w813944, -, w216861⟩ := adm.rounded hA w573381 hv'
    (by linarith only [w,hR,hU,adm.short_le]) (by linarith only [w,hR,hU,adm.short_le]) (by linarith only [hD,j2,w513829])
    (by linarith only [hD,j2,w513829])
  obtain ⟨y₀, w896664, w798365⟩ := adm.triple_project hA hlo hU lim 𝒮 B z (fun p => a p ⊞₂ a' p) θ two w352388
    w536605 w813944 (by linarith only [w,hR,room]) (by linarith only [cost,six,hD,sq]) w001209 hθ
  refine ⟨B.g 6 • y₀, fun p => w831599 B.w864864 (w430135 θ B (a p ⊞₂ a' p)),
    (w896664.g hA _).mono (by linarith only [adm.product_floor,room]) ?_, fun p => w348128 _ _,
    (((w216861.v873474 w798365).v873474 hX).v873474 hY).mono ?_ fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  · have le : s.lam ^ 2 ≤ credit s := (pow_le_pow_right₀ h1 (by decide : 2 ≤ 3)).trans adm.credit_floor
    linarith only [cost,pay,le,inc,sq_nonneg s.lam]
  · linarith only [adm.shrink (show 2 ≤ 5 by decide),adm.first_loss,adm.tiny 1]
  have w833574 : dist (A.w420401 p.1 z) ((𝒮 p).v133105 (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [w379801.w046540]
    linarith [dist_triangle (A.w420401 p.1 z) (A.w420401 p.1 v ⊞₂ A.w420401 p.1 v') ((𝒮 p).v133105 (a p) ⊞₂ (𝒮 p).v133105 (a' p)),
      w933315 (A.w420401 p.1 v) (A.w420401 p.1 v') ((𝒮 p).v133105 (a p)) ((𝒮 p).v133105 (a' p)), w173738 p hx, na' p hy]
  have w159705 := (w469651 p)
  have w925231 : ∀ E, w648824 s E (w136914 B.X) → dist (a p) ((y p).up 2 E) ≤ 2 * e := fun E hE => by
    rw [← w379801.w739804 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).v133105 (a p)) ((𝒮 p).v133105 ((y p).up 2 E)) (A.w420401 p.1 v), hx E hE, w173738 p hx,
      dist_comm (A.w420401 p.1 v) ((𝒮 p).v133105 (a p))]
  have w057469 : ∀ E, w648824 s E (w136914 B.Y) → dist (a' p) ((y' p).up 2 E) ≤ 2 * e := fun E hE => by
    rw [← w379801.w739804 (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).v133105 (a' p)) ((𝒮 p).v133105 ((y' p).up 2 E)) (A.w420401 p.1 v'), hy E hE, na' p hy,
      dist_comm (A.w420401 p.1 v') ((𝒮 p).v133105 (a' p))]
  have w305471 := fun E : w131897 → ZMod ((p.1 : ℕ) ^ 2) => w409602 (E := E) w400991 B (sz p) (w023496 p) hj (θ := θ) (heqv p).1 (heqv p).2 w925231 w057469 (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' w745764 => ?_, fun E hE hpr => ?_⟩
  · rw [w484024]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, w636585, hpr⟩ := (sz p).w104601 (w248530 B 6) ((sz p).w287994 B 6).v206528
    obtain ⟨g, E₂, -, w412413, -, -, hn⟩ := w305471 E₀ w636585 (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := w369767.w058781 (w551233.w289219 hjn hjn w412413) w745764
    rw [← w379383 (w023496 p) θ (heqv p).1 (heqv p).2 (w551233.w289219 hjn hjn w412413), (w406459 _ _).1]
    linarith [w188791 (w480704 θ (y p) (y' p) (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E₀) (v040221 (p.1 : ℕ) (j + 1) ∘ E₂))
      (w430135 θ B (a p ⊞₂ a' p)), dist_comm (w480704 θ (y p) (y' p) (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E₀) (v040221 (p.1 : ℕ) (j + 1) ∘ E₂))
      (w430135 θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, w412413, iY, w487534, hn⟩ := w305471 E hE hpr
    have w656764 := w551233.w289219 hjn hjn w412413
    have hu : v050344 (v908891 B.Y (w248530 B 6)) (w430135 θ B (a p ⊞₂ a' p)) := by
      have : v050344 (w886509 B.I) (w430135 θ B (a p ⊞₂ a' p)) := by
        rw [Lift.w664140 B two w352388 (w023496 p) θ (w001209 p)]
        exact w348128 _ _
      exact this.mono (w181844.w161581 (B.w945478 two w352388).2 (w439954 B 6))
    have hc := (w604824 (w023496 p) w656764.1 (w290947 (heqv p).1 (heqv p).2 w656764) θ).mono
      (w181844.w810160 (w181844.w240671 _ _) (w181844.w918754 _ _))
    have w401054 := w507686 iY (w181844.w240671 _ _) hu
    have w181725 := w507686 (E := v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E) (V := v040221 (p.1 : ℕ) (j + 1) ∘ E₂) (w181844.w838602 w487534 fun ω ω' h => congrArg (v040221 (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (v040221 (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have w033666 : Eqv fun F : w131897 → ZMod ((p.1 : ℕ) ^ 2) => y₄ p (v040221 (p.1 : ℕ) (j + 1) ∘ F) := (w469651 p).1.comp (w884073 hjn)
    have key : dist (w831599 B.w864864 (w430135 θ B (a p ⊞₂ a' p))) (y₄ p (v040221 (p.1 : ℕ) (j + 1) ∘ w205776 g E)) ≤ 12 * e := by
      rw [(w469651 p).2 _ _ w656764, ← w401054, w480704, ← w181725]
      exact (w207485 _ _ _).trans hn
    rw [← _root_.dist_smul g, w348128 _ _ g hg]
    exact (w033666 g E hE).symm ▸ key

end ErdosWoods.Three.Residue
