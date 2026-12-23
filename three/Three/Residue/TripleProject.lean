import Three.Residue.TripleAdd
import P.M71915

/-!
# Project the three-point interpolation twice

Use the common aperture with μ=1. The first projection is onto
the coordinate support, the second onto the desired box label.
The total exceptional weight is less than 1/(2λ). Adapted from
P.M71915.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

open w080701.w849039
namespace Window
variable [v080436] {s : Sc} (h : Window s)
include h

theorem triple_loss :
    s.w109547 4 + loss s.lam + loss s.lam + loss s.lam ≤ s.w109547 1 / 2 := by
  linarith only [h.rat_loss,h.first_loss,h.shrink (by decide : 2 ≤ 4),h.tiny 1]

variable {A : v746865} {d : v622112 A} (hA : d.w339979 2000)
include hA

theorem triple_project {U : ℝ} (hlo : 1 ≤ U) (hU : U * stageWidth s ≤ shortWidth s)
    (lim : 10^6 * U ≤ v594492 s^21) (𝒮 : w181769.w889322 A 2 10 s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) {R D : ℝ} (w226452 : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (w536605 : Real.log q + Real.log q' ≤ v594492 s ^ 2) (hz : IsRat d z R D)
    (hR : 4 * R ≤ U * stageWidth s) (hD : D ≤ s.J^2/10)
    (fix : ∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) (hθ : (θ : ℝ) ≤ 2 * s.lam) :
    ∃ w, IsRat d w (3 * R + 3 * s.lam * v594492 s ^ 2) (3 * D + 3 * (U * credit s)) ∧
      w953472 (s.w109547 1 / 2) fun p =>
        dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 (w430135 θ B (w226452 p)))) ≤
            3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20 ∧
          w225675 (w962033 (w430135 θ B (w226452 p))) ≤
            3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20 := by
  have h1 : 1 ≤ s.lam := by linarith only [h.scale]
  have w023496 := h.at_least_seven
  have e : loss 1 ≤ 1 := by norm_num [loss]
  have low := h.product_floor
  have hp : 0 < credit s := h.credit_pos
  have range : 3 * R + 3 * s.lam * v594492 s ^ 2 ≤ U * stageWidth s := by
    have b := le_mul_of_one_le_left ((by norm_num : (0:ℝ) ≤ 2).trans h.stage_pos) hlo
    linarith only [hR,h.stage_floor,b,low]
  have fee := h.funded lim
  have pay := le_mul_of_one_le_left hp.le hlo
  have height : 3 * D + 3 * (U * credit s) ≤ 2 * s.J^2 := by
    linarith only [fee,hD,pay,hp,sq_nonneg s.J]
  rw [← Lift.w048583 B hq hq'] at w536605
  obtain ⟨v, w713781, w501282⟩ := h.triple_add hA (fun i => B.g (w074350 i) • z) B.I θ (fun _ => hz.g hA _)
    (hR.trans hU) hD w536605 hθ
  obtain ⟨u, w330792, -, w929227⟩ := h.project hA hlo (hU.trans h.short_le) 𝒮 (w886509 B.I) (fun p => w512847 p.1 (fun i => (w074350 i : ℤ))
    (fun i => B.g (w074350 i) • w226452 p) 6 ⊞₂ θ • w457746 (𝒮 p).W B.I) (w824000 _).1 w713781
    (le_refl 1) h1 (by linarith only [range,low,hU,h.short_le]) (by linarith only [height,hp,pay])
  have w325444 : Loc B.w864864 := Loc.w205776 ⟨_, w542097 q B.w688841⟩ _
  obtain ⟨w, w896664, -, w804675⟩ := h.project hA hlo (hU.trans h.short_le) 𝒮 B.w864864
    (fun p => w430135 θ B (w226452 p)) w325444 w330792 (le_refl 1) h1
    (by linarith only [range,low,hU,h.short_le]) (by linarith only [height,hp,pay])
  have w763732 := h.centre hA 𝒮 (fun p => w430135 θ B (w226452 p)) w330792 (le_refl 1) h1
    (by linarith only [range,low,hU,h.short_le]) (by linarith only [height,hp,pay])
  refine ⟨(B.g 6)⁻¹ • w, (w896664.g hA _).mono (by linarith only [low]) (by linarith only [pay]),
    (((w501282.v873474 w929227).v873474 w804675).v873474 w763732).mono h.triple_loss ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).v133105 (B.g (w074350 i) • w226452 p)
  rw [← Lift.w664140 B hq hq' (w023496 p) _ (fix p), w379801.w046540, w379801.w460046, w379801.w847150,
    w379801.w233226 _ (w085346 (w023496 p))] at h₂
  have w501155 : ∀ g : w328301, dist (A.w420401 p.1 (g • z)) ((𝒮 p).v133105 (g • w226452 p)) = dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) :=
    fun g => by rw [w484024, w379801.w787094, _root_.dist_smul]
  simp only [w501155, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [w484024, smul_inv_smul]
  exact ⟨by linarith, by linarith⟩

end Window
end ErdosWoods.Three.Residue
