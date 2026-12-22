import SpectralProjectEndpoints
import SpectralMatchedJet

/-!
# All matched residue readings survive at their midpoint depths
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
  {x y : R → X → 𝓞 K} {h : R → ℝ} {F G : Reading L.series E}

open ErdosWoods.Comparison.Orders.Metric (promote gain gain_bounds MatchLayer layerSet
  midpoint MatchPrime)
variable {i : R} {B : Matrix R R (𝓞 K)} {q : R → ℕ} {f : R ≃ R}
  {G₀ : ℝ} {n : ℕ}
  (A : Endpoints M N h t H x y F G) (J : MatchLayer M B N q f h H G₀ n)

open Width
variable {w : FinPlace K} {k : R} (D : MatchPrime N w k h H)

def residueRow (M : Matrix R R (𝓞 K)) (x y : R → X → 𝓞 K) (i : R) :=
  applyRows D.C (reduceRows (Res.red w) (coupled N (applyRows M x) y)) i

include A
theorem prime_forward (i : R) :
    residueRow D M x y i ∈ visible (Res w) F (t + promote h H {k} (D.p i)) := by
  let z := promote h H {k} (D.p i)
  have hr : z ∈ Set.Icc 0 H := promote_range A.range _ _
  have Ar := A.project (Res.red w)
  rw [residueRow,reduce_coupled,reduce_apply]
  refine matched_residue (fun r hr => ?_) (fun r =>
    visible_anti (by linarith [hr.2]) (Ar.high r))
  have hh : z ≤ h r := le_of_not_gt fun hl => hr (D.active i r hl)
  exact visible_anti (by linarith) (Ar.forward r)

theorem prime_reverse (i : R) :
    residueRow D M x y i ∈ visible (Res w) G (t + (H - h i)) := by
  rw [residueRow,reduce_coupled,reduce_apply]
  exact (A.project (Res.red w)).reverse_matched D.first i

theorem prime_midpoint (i : R) :
    Middle F G (see L.series E (t+H/2 + gain h (promote h H {k}) D.p i)
      (residueRow D M x y i)) := by
  rcases (gain_bounds A.range {k} D.p i).1.eq_or_lt with h0|hp
  · rw [←h0,add_zero]
    have hc : Middle F G (listen L.series E (t+H/2) (coupled N (applyRows M x) y)) :=
      Middle.collect fun l =>
        Middle.tap (mem_visible.mp (A.both l)) (mem_visible.mp (A.reverse l)) (by ring)
    apply hc.mono
    apply mem_visible.mp
    exact rows_all (fun l => visible_map (Res.red w) (listens.mp le_rfl l)) D.C i
  exact Middle.tap (mem_visible.mp (prime_forward A D i))
    (mem_visible.mp (prime_reverse A D i)) (by linarith only [Metric.midpoint hp H])

#print axioms prime_midpoint

end ErdosWoods.Comparison.Orders.Tree.Polar
