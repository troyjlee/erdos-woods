import SpectralCommonRead

/-!
# Obtain matched jet combinations at the full forward depths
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

omit [Fintype R] [LinearOrder R] in
theorem promote_range (rh : ∀ i, h i ∈ Set.Icc 0 H) (l : Finset R) (i : R) :
    promote h H l i ∈ Set.Icc 0 H := by
  unfold promote
  split
  · exact ⟨(rh i).1.trans (rh i).2,le_rfl⟩
  · exact rh i

include A
theorem jet_forward (ht : 0 ≤ t) (hx : ∀ k, E.Typed I (x k)) (hy : ∀ k, E.Typed I (y k))
    (hz : CanCancel T B.det)
    (hm : ∀ k, n ≤ q k → x k ∈ jetVisible T I s n g F (t+H)) (i : R) :
    applyRows J.C (coupled N (applyRows M x) y) i ∈
      jetVisible T I s n g F (t + promote h H (layerSet q f n) (J.p i)) := by
  let z := promote h H (layerSet q f n) (J.p i)
  have hr : z ∈ Set.Icc 0 H := promote_range A.range _ _
  have ha : 0 ≤ t+z := add_nonneg ht hr.1
  apply jet_divide T s n hz
  apply matched_jets J.combine
  · intro k hk
    have hh : z ≤ h k := le_of_not_gt fun hl => hk (J.literal i k hl)
    exact jet_of_visible T s n (applyRows_typed hx M k) ha
      (visible_anti (by linarith) (A.forward k))
  · intro k hk
    have hn : n ≤ q k := le_of_not_gt fun hl => hk (J.active i k hl)
    exact jet_anti T s n ha (by linarith [hr.2]) (hm k hn)
  · intro k
    exact jet_of_visible T s n (hy k) ha (visible_anti (by linarith [hr.2]) (A.high k))

#print axioms jet_forward

end ErdosWoods.Comparison.Orders.Tree.Polar
