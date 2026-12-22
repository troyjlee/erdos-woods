import SpectralReverseForecast
import SpectralReverseHeight
import SpectralJetMatch

/-!
# Reverse rows with simultaneous jet matches and embedding bounds
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

variable {A : Type} [Fintype A] (q : A → R → ℕ) (f : A → R ≃ R)
  (B : A → Matrix R R (𝓞 E)) (h : R → ℝ) (H ε G : ℝ)

structure Opposite (Q : R → ℕ) where
  T : Matrix R R (𝓞 E)
  lower : T.IsLowerTriangular
  diagonal : ∀ i, T i i = Q i
  regular : T.det ≠ 0
  height : Short (T*M) (exp (G^4))
  forecast : ∀ τ : E →+* ℂ, ∀ i,
    (∑ k, ‖τ ((T*M) i k:E)‖^2 * (S k)^2) + 1 ≤
      exp (2 * (gs (weighted M S τ) earlier i + log (Q i) + ε))
  unit : ∀ x, |(Algebra.norm ℤ (B x).det:ℝ)| < exp (G^6)
  jet : ∀ x a, MatchLayer M (B x) T (q x) (f x) h H G a

variable {M S q f B h ε}

theorem opposite_exists (hm : M.det = 1) (hs : ∀ j, 0 < S j)
    (hb : ∀ x, PivotBasis M (q x) (f x) (B x)) (hh : Antitone h) (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop, ∀ Q : R → ℕ, (∀ i, G < Q i) → (∀ i, (Q i:ℝ) ≤ exp (G^3)) →
      Nonempty (Opposite M S q f B h H ε G Q) := by
  obtain ⟨F⟩ := fitted M S
  filter_upwards [F.forecast hε hm hs,eventually_all.mpr (fun x => (hb x).match_all hh H),
    F.growth M,eventually_all.mpr (fun x => F.growth (B x).adjugate),
    eventually_ge_atTop (0:ℝ)] with G hf hj ht hB h0
  intro Q hl hu
  have hreg := F.regular Q fun i => Nat.ne_of_gt (by exact_mod_cast (h0.trans_lt (hl i)))
  exact ⟨F.reverseMatrix Q,F.lower Q,F.diagonal Q,hreg,ht Q hu,hf Q hl,
    fun x => (hj x).1,fun x a => ((hj x).2 _ hreg (hB x Q hu) a).some⟩

#print axioms opposite_exists

end ErdosWoods.Comparison.Orders.Metric
