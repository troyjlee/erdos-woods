import SpectralForwardJet

/-!
# The full matched jet saving survives interpolation at the midpoint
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

include A
theorem matched_base (C : Matrix R R (𝓞 K)) (i : R) :
    Middle F G (see L.series E (t+H/2) (applyRows C (coupled N (applyRows M x) y) i)) := by
  have hc : Middle F G (listen L.series E (t+H/2) (coupled N (applyRows M x) y)) :=
    Middle.collect fun k =>
      Middle.tap (mem_visible.mp (A.both k)) (mem_visible.mp (A.reverse k)) (by ring)
  exact hc.mono (mem_visible.mp (rows_all (listens.mp le_rfl) C i))

theorem matched_jet (ht : 0 ≤ t) (he : g.hi*(t+H) ≤ b.energy)
    (hx : ∀ k, E.Typed I (x k)) (hy : ∀ k, E.Typed I (y k))
    (hz : CanCancel T B.det)
    (hm : ∀ k, n ≤ q k → x k ∈ jetVisible T I s n g F (t+H)) (i : R) :
    Middle F G (watch T I s n g E
      (t+H/2 + gain h (promote h H (layerSet q f n)) J.p i)
      (applyRows J.C (coupled N (applyRows M x) y) i)) := by
  have hu := applyRows_typed (coupled_typed (applyRows_typed hx M) hy N) J.C i
  rcases (gain_bounds A.range (layerSet q f n) J.p i).1.eq_or_lt with h0|hp
  · rw [←h0,add_zero]
    have hz' : 0 ≤ t+H/2 := by linarith [(A.range i).1,(A.range i).2]
    exact (matched_base A J.C i).mono (from_literal T s n hu hz')
  have hw := promote_range A.range (layerSet q f n) (J.p i)
  refine common_read T s n hu (add_nonneg ht hw.1)
    (add_nonneg ht (sub_nonneg.mpr (A.range i).2)) ?_ ?_ ?_
    (jet_forward T s A J ht hx hy hz hm i) (A.reverse_matched J.first i)
  · linarith only [Metric.midpoint hp H]
  · exact (mul_le_mul_of_nonneg_left (by linarith [hw.2]) g.hi_pos.le).trans he
  · exact (mul_le_mul_of_nonneg_left (by linarith [(A.range i).1]) g.hi_pos.le).trans he

#print axioms matched_jet

end ErdosWoods.Comparison.Orders.Tree.Polar
