import P.M81167
import P.M48627
import P.M82282
import P.M72871
import P.M11504

/-!
# Midpoint exposure at a single Gaussian threshold

An exact midpoint in the cone of filtrations maximizes the sum of the
two endpoint scores at every threshold. The proof integrates the
nonnegative gap, then uses left continuity of the filtration.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal BigOperators Topology
noncomputable section

namespace ErdosWoods.Three.Decoupled.Hinge
open w357961 w560912 w903466 w919496 w560388

variable {L : Type} [w694147 L] {x y w : w560912 L}

open private w019925 from P.M48627

theorem score_add (x y : w560912 L) (b : ℝ) :
    w530770 (v777704 ((x ⊞₂ y).step b)) (x ⊞₂ y) =
    w530770 (v777704 ((x ⊞₂ y).step b)) x + w530770 (v777704 ((x ⊞₂ y).step b)) y := by
  let u := x ⊞₂ y
  let f := fun (v : w560912 L) (a : ℝ) => w530770 (v777704 (u.step a)) v
  let g := fun (v : w560912 L) (a : ℝ) => f v a - if a ≤ 0 then v.v463997 else 0
  have h (v : w560912 L) : Integrable (g v) volume := w527455 u v
  have e : f u - (f x + f y) = g u - (g x + g y) := by
    ext a
    simp only [g, Pi.sub_apply, Pi.add_apply, u, w115079]
    split <;> ring
  have hnn : ∀ a, 0 ≤ (f u - (f x + f y)) a := fun a => sub_nonneg.mpr (w828581 _ _ _)
  have hzero : (∫ a, (f u - (f x + f y)) a) = 0 := by
    rw [e, Pi.sub_def, integral_sub (h u) ((h x).add (h y)), Pi.add_def, integral_add (h x) (h y)]
    have eq (v : w560912 L) : (∫ a, g v a) = w530770 u v := (w447700 u v).symm
    rw [eq,eq,eq, w206583]
    have hx := w828581 x x y
    have hy := w828581 y x y
    have hu := w828581 u x y
    rw [w044525 y x] at hy
    rw [w206583] at hx hy hu
    unfold u at *
    rw [w044525 x (x ⊞₂ y)] at hx
    rw [w044525 y (x ⊞₂ y)] at hy
    linarith only [hx,hy,hu,w909958 x y]
  have hc (v : w560912 L) : Tendsto (f v) (𝓝[<] b) (𝓝 (f v b)) :=
    ((w491093.comp (Continuous.prodMk_left v)).tendsto _).comp (w646039 u b)
  have hi : Integrable (f u - (f x + f y)) volume := e.symm ▸ (h _).sub ((h _).add (h _))
  exact sub_eq_zero.mp (w019925 ((integral_eq_zero_iff_of_nonneg hnn hi).mp hzero)
    ((hc _).sub ((hc _).add (hc _))))

theorem score_max (x : w560912 L) (S : L) (b : ℝ) :
    w530770 (v777704 S) x - b * val S ≤
      w530770 (v777704 (x.step b)) x - b * val (x.step b) := by
  have lo := w780691 (inf_le_right : S ⊓ x.step b ≤ x.step b) le_rfl
  have hi := w493756 (inf_le_left : S ⊓ x.step b ≤ S) le_rfl
  linarith

theorem score_margin (x : w560912 L) (S : L) (b : ℝ) {r : ℝ} (_hr : 0 < r) :
    r * rel (x.step (b+r)) S ≤
      (w530770 (v777704 (x.step b)) x - b * val (x.step b)) -
      (w530770 (v777704 S) x - b * val S) := by
  have lo := w780691 (inf_le_left : x.step (b+r) ⊓ S ≤ x.step (b+r)) le_rfl
  have sm := w047084.w057316 x (x.step (b+r)) S
  have a := score_max x (x.step (b+r) ⊔ S) b
  unfold rel
  linarith only [a,sm,lo,congrArg (fun t => b * t) (w391512 (x.step (b+r)) S)]

theorem midpoint {x y w : w560912 L} (hm : x ⊞₂ y = (2:ℝ≥0) • w) (b : ℝ) :
    w530770 (v777704 (w.step b)) x + w530770 (v777704 (w.step b)) y =
      2 * w530770 (v777704 (w.step b)) w := by
  have h := score_add x y (2*b)
  rw [hm,w927538 (by norm_num : (2:ℝ≥0) ≠ 0), w659468, NNReal.coe_ofNat,
    show 2*b / 2 = b by ring] at h
  exact h.symm

theorem margin {x y w : w560912 L} (hm : x ⊞₂ y = (2:ℝ≥0) • w) :
    (w225675 x + w225675 y - 2*w225675 w)*w225675 w ≤ dist w x ^ 2 := by
  have h₁ := w828581 x x y
  have h₂ := w828581 y x y
  have h₃ := w828581 ((2:ℝ≥0) • w) x y
  have h₄ := w909958 x y
  rw [hm,w659468,w206583,NNReal.coe_ofNat, w044525 x w] at h₁
  rw [hm,w659468,w206583,NNReal.coe_ofNat, w044525 y w,w044525 y x] at h₂
  rw [hm,w206583,w889675,w126598,w126598,NNReal.coe_ofNat] at h₃
  rw [hm,w889675,NNReal.coe_ofNat] at h₄
  rw [v758105]
  linarith only [h₁,h₂,h₃,h₄,sq_nonneg (w225675 x-w225675 w),sq_nonneg (w225675 y-w225675 w)]

end ErdosWoods.Three.Decoupled.Hinge
