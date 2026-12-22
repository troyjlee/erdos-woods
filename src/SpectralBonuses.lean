import SpectralEarned
import SpectralPolarize

/-!
# Varying the matched readings above an auxiliary floor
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


theorem Adjustable.jet (hr : E.Typed I r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (he : g.hi * (t+d) ≤ b.energy) (hb : r ∈ visible (𝓞 K) U t) :
    Adjustable U (fun θ => watch T I s j g E (t+θ*d) r) := by
  have upper {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) : g.hi * (t+θ*d) ≤ b.energy := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) g.hi_pos.le) he
    exact mul_le_of_le_one_left hd hθ.2
  refine ⟨?_,fun a ha e hd' x hx => ?_⟩
  · simp only [zero_mul,add_zero]
    exact (from_literal T s j hr ht).trans (mem_visible.mp hb)
  · exact watch_interp T s j hr hx
      (add_nonneg ht (mul_nonneg ha.1 hd)) (add_nonneg ht (mul_nonneg hd'.1 hd))
      (by ring) (upper ha) (upper hd')

def jetBonus (I : Sector) (g : Band) (t : ℝ)
    (y : R → Y → 𝓞 K) (A₀ : Env Y) (i : R) (θ : ℝ) :=
  watch T I s n g A₀
    (t+H/2 + θ*gain h (promote h H (layerSet q f n)) J.p i) (applyRows J.C y i)

def residueBonus (L : ScaledModel v κ) (t : ℝ)
    (y : R → Y → 𝓞 K) (A₀ : Env Y) (i : R) (θ : ℝ) :=
  see L.series A₀ (t+H/2 + θ*gain h (promote h H {k}) D.p i)
    (applyRows D.C (reduceRows (Res.red w) y) i)

variable {V : Reading L.series A₀}

theorem adjust_jet (ht : 0 ≤ t) (hr : ∀ i, h i ∈ Set.Icc 0 H)
    (he : g.hi*(t+H) ≤ b.energy) (hy : ∀ l, A₀.Typed I (y l))
    (hb : ∀ l, y l ∈ visible (𝓞 K) V (t+H/2)) (i : R) :
    Adjustable V (jetBonus T s J I g t y A₀ i) := by
  have ha := gain_bounds hr (layerSet q f n) J.p i
  exact Adjustable.jet T s n (applyRows_typed hy J.C i)
    (by linarith [(hr i).1,(hr i).2]) ha.1
    ((mul_le_mul_of_nonneg_left (by linarith [ha.2]) g.hi_pos.le).trans he)
    (rows_all hb J.C i)

theorem adjust_residue (hb : ∀ l, y l ∈ visible (𝓞 K) V (t+H/2)) (i : R) :
    Adjustable V (residueBonus D L t y A₀ i) := by
  refine Adjustable.literal (mem_visible.mp ?_)
  exact rows_all (fun l => visible_map (Res.red w) (hb l)) D.C i

#print axioms adjust_jet
#print axioms adjust_residue

end ErdosWoods.Comparison.Orders.Tree.Polar
