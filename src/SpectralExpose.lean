import SpectralBonuses
import SpectralJetUnit

/-!
# Exposing one auxiliary coordinate in descending order
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep (see)
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {X : Type} [Fintype X] [Nonempty X] {E : Env X} {I : Sector}
  {t a d H : ℝ} {g : Band} {W : World L.series} {r : X → 𝓞 K}
  (T : Frame L.series P b) (s : Jets.Slot v.resPrime K) (j : ℕ)
variable {U : Reading L.series E}
variable {R : Type} [Fintype R] [LinearOrder R] {M N : Matrix R R (𝓞 K)}
  {Y : Type} [Fintype Y] [Nonempty Y] {A₀ : Env Y}
  {x : R → X → 𝓞 K} {y : R → Y → 𝓞 K} {h : R → ℝ}
  {F G : Reading L.series (E.prod A₀)}

open ErdosWoods.Comparison.Orders.Metric (promote gain gain_bounds MatchLayer layerSet
  midpoint MatchPrime)
variable {i : R} {B : Matrix R R (𝓞 K)} {q : R → ℕ} {f : R ≃ R}
  {G₀ : ℝ} {n : ℕ}
  (A : Endpoints M N h t H (fromLeft Y x) (fromRight X y) F G) (J : MatchLayer M B N q f h H G₀ n)

open Width
variable {w : FinPlace K} {k : R} (D : MatchPrime N w k h H)

variable {V : Reading L.series A₀} {θ : ℝ}

theorem expose_jet (ht : 0 ≤ t) (hr : ∀ i, h i ∈ Set.Icc 0 H)
    (hθ : 0 ≤ θ) (hy : ∀ l, A₀.Typed I (y l)) (hp : G₀^6 < Real.log v.resPrime.val)
    (hb : jetBonus T s J I g t y A₀ i θ ≤ V)
    (he : ∀ l, i < l → y l ∈ visible (𝓞 K) V (t+H/2 + θ*(H/2))) :
    y i ∈ jetVisible T I s n g V
      (t+H/2 + θ*gain h (promote h H (layerSet q f n)) J.p i) := by
  have ha := gain_bounds hr (layerSet q f n) J.p i
  refine jet_divide T s n (cancel_short T hp (J.diag i) (J.short i)) ?_
  refine expose_auxiliary J.first ((mem_jet T s n (applyRows_typed hy J.C i)).mpr hb) ?_
  intro l hl
  exact jet_of_visible T s n (hy l)
    (add_nonneg (by linarith [(hr i).1,(hr i).2]) (mul_nonneg hθ ha.1))
    (visible_anti (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.2 hθ)) (he l hl))

theorem expose_residue (hr : ∀ i, h i ∈ Set.Icc 0 H) (hθ : 0 ≤ θ)
    (hb : residueBonus D L t y A₀ i θ ≤ V)
    (he : ∀ l, i < l → y l ∈ visible (𝓞 K) V (t+H/2 + θ*(H/2))) :
    see L.series A₀ (t+H/2 + θ*gain h (promote h H {k}) D.p i)
      (Res.red w ∘ y i) ≤ V := by
  have ha := gain_bounds hr {k} D.p i
  refine mem_visible.mp (visible_divide (D.diag i) ?_)
  refine expose_auxiliary (y:=reduceRows (Res.red w) y) D.first (mem_visible.mpr hb) ?_
  intro l hl
  exact visible_map (Res.red w)
    (visible_anti (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha.2 hθ)) (he l hl))

#print axioms expose_jet
#print axioms expose_residue

end ErdosWoods.Comparison.Orders.Tree.Polar
