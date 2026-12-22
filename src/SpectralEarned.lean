import SpectralSplitArguments
import SpectralPrimeMidpoint

/-!
# Transfer matched jet and residue depths to the common auxiliary alphabet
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

include A
theorem earn_jet (ht : 0 ≤ t) (he : g.hi*(t+H) ≤ b.energy)
    (hx : ∀ l, E.Typed I (x l)) (hy : ∀ l, A₀.Typed I (y l))
    (hz : CanCancel T B.det)
    (hm : ∀ l, n ≤ q l → fromLeft Y x l ∈ jetVisible T I s n g F (t+H)) (i : R) :
    Earned F G (watch T I s n g A₀
      (t+H/2 + gain h (promote h H (layerSet q f n)) J.p i) (applyRows J.C y i)) := by
  have hx' : ∀ l, (E.prod A₀).Typed I (fromLeft Y x l) :=
    fun l => (hx l).comp Env.local_fst
  have hy' : ∀ l, (E.prod A₀).Typed I (fromRight X y l) :=
    fun l => (hy l).comp Env.local_snd
  have e := matched_jet T s A J ht he hx' hy' hz hm i
  rw [split_arguments] at e
  exact Earned.jet (applyRows_typed (applyRows_typed (applyRows_typed hx M) N) J.C i)
    (applyRows_typed hy J.C i) e

theorem earn_residue (i : R) :
    Earned F G (see L.series A₀ (t+H/2 + gain h (promote h H {k}) D.p i)
      (applyRows D.C (reduceRows (Res.red w) y) i)) := by
  have e := prime_midpoint A D i
  rw [residueRow,split_residues] at e
  exact Earned.literal e

#print axioms earn_jet
#print axioms earn_residue

end ErdosWoods.Comparison.Orders.Tree.Polar
