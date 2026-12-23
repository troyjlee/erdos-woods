import Three.Charts.Back
import Three.Arithmetic.Selection

/-!
# Error allowances before normalization

These are the four estimates from P.M11911, P.M40186, and P.M99090
used in P.M98938 with a common error ε after division by σ J.
Only the small factor case is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Precision
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w756867 w935253)
open w403962 w403962.w816080
open w439130.G (w036615)
open Arithmetic (Atom Allowed Bounded LatticeData Query send)
variable {A : v746865} {d : v622112 A} {n k w D : ℕ} {ε : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {τ : ι → ℝ≥0}
variable {K : w444176 d n}


structure Estimates {a : v235887 K dep τ} (V : a.v295377) (ε : ℝ) : Prop where
  add : 4 ≤ ε*(K.w338779*K.J)
  upper (z : ι → ℤ)
      (x : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (hx : x.v783589 a.w736792)
      (hw : w756867 x ≤ K.Q) : a.w653858 z (x.eval V.w130487) ≤ ε*(K.w338779*K.J)
  lower (z : ι → ℤ) (x : G.v995607 dep (ι → ℤ)) (hz : a.v732368 z) (hx : a.w736792 x)
      (w869464 : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ w874569 K a.q a.w734448 x.y)) :
      -(ε*(K.w338779*K.J)) ≤ a.w653858 z (V.w130487 x)
  factor (z : ι → ℤ) (l : ι) (u : ℕ)
      (g b : ℝ) (s : w036615 dep → ℝ≥0) (hz : a.v732368 z) (hl : dep l = 1) (w147078 : 0 < z l)
      (hu : (u : ℤ) ∣ z l) (hg : 0 ≤ g) (w298011 : g ≤ 1)
      (w721173 : ∀ β, s β = if G.w036615.v153197 β = l then 1 else 0) :
      w683092.w996999 A u (g * K.w338779) (V.w130487 ⟨z, s, 0, b⟩) (V.w130487 ⟨0, s, 0, b
          - g⟩) ≤
        ε*(K.w338779*K.J)
  liouville (z : ι → ℤ) (ω : ι → ℝ≥0)
      (γ : ℝ) (x x' : w689164 (G.v995607 dep (ι → ℤ))) (hz : a.v732368 z) (w040236 : a.w655499 ω)
      (hω : ∀ l, ω l ≤ 1) (w732723 : ∀ l, ω l ≠ τ l → z l = 0) (hx : x.v783589 a.w736792)
      (hx' : x'.v783589 a.w736792) (hw : w756867 x + w756867 x' ≤ K.Q)
      (w085086 : ∀ β, x.eval V.w130487 ≤ V.w130487 ⟨0, 0, Pi.single β 1, 0⟩)
      (w562577 : (x.eval V.w130487 ⊔ x'.eval V.w130487) ⊓
        V.w130487 ⟨0, 0, fun β => ω (G.w036615.v153197 β), γ⟩ ≤ x'.eval V.w130487) :
      w620020.w695190 A a.q (x.eval V.w130487) (x'.eval V.w130487) ≤
        γ * K.w338779 * K.J * w919496.rel (x.eval V.w130487) (x'.eval V.w130487) -
          a.w653858 z (x.eval V.w130487) - a.w653858 0 (x'.eval V.w130487) +
          ε*(K.w338779*K.J)

end ErdosWoods.Three.Precision
