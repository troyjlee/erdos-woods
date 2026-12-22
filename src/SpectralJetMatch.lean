import SpectralJetMixture
import SpectralPivotHeight

/-!
# Controlled matching at the auxiliary scale for a whole jet layer
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}
variable {T B : Matrix R R (𝓞 E)} {h : R → ℝ} {H G : ℝ} {f : R ≃ R}

structure MatchLayer (M B T : Matrix R R (𝓞 E)) (q : R → ℕ) (f : R ≃ R)
    (h : R → ℝ) (H G : ℝ) (a : ℕ) where
  p : R ≃ R
  C : Matrix R R (𝓞 E)
  first : C.IsUpperTriangular
  diag : ∀ i, C i i ≠ 0
  short : ∀ i, |(Algebra.norm ℤ (C i i):ℝ)| < exp (G^6)
  L : Matrix R R (𝓞 E)
  A : Matrix R R (𝓞 E)
  combine : B.det • (C*(T*M)) = L*M + A
  literal : ∀ i k, h k < promote h H (layerSet q f a) (p i) → L i k = 0
  active : ∀ i k, q k < a → A i k = 0
  rebate : (∑ j ∈ layerSet q f a, (H-h j))/2 ≤
    ∑ i, gain h (promote h H (layerSet q f a)) p i

theorem PivotBasis.match_all (b : PivotBasis M q f B) (hh : Antitone h) (H : ℝ) :
    ∀ᶠ G : ℝ in atTop, |(Algebra.norm ℤ B.det:ℝ)| < exp (G^6) ∧
      ∀ T : Matrix R R (𝓞 E), T.det ≠ 0 → Short (T*B.adjugate) (exp (G^4)) →
        ∀ a : ℕ, Nonempty (MatchLayer M B T q f h H G a) := by
  have hG : Tendsto (fun G : ℝ => exp (G^6)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 6 ≠ 0))
  filter_upwards [hG.eventually (eventually_gt_atTop |(Algebra.norm ℤ B.det:ℝ)|),
    short_denominators (R:=R) (E:=E)] with G hg hs
  refine ⟨hg,?_⟩
  intro T ht hT a
  have hn : (T*B.adjugate).det ≠ 0 := by
    rw [det_mul,det_adjugate]
    exact mul_ne_zero ht (pow_ne_zero _ b.regular)
  obtain ⟨C,p,d,hc⟩ := match_depths hn (by positivity : 0 ≤ G^4) hT
    (promote h H (layerSet q f a))
  exact ⟨p,C,d.first,d.diag,hs C hc,_,_,mixture C T B M _,
    b.literal hh d,b.source a _,gain_sum h H _ p⟩

#print axioms PivotBasis.match_all

end ErdosWoods.Comparison.Orders.Metric
