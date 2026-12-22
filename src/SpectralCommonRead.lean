import SpectralEndpoints
import SpectralJetVisible

/-!
# Typed combinations of jet readings at arbitrary lower heights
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

omit [Fintype X] [Nonempty X] [NumberField K] [LinearOrder R] in
theorem applyRows_typed (hx : ∀ i, E.Typed I (x i)) (C : Matrix R R (𝓞 K)) (i : R) :
    E.Typed I (applyRows C x i) := by
  intro a b hab
  simp only [applyRows,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun k _ => by rw [hx k hab]

omit [Fintype X] [Nonempty X] [NumberField K] [LinearOrder R] in
theorem coupled_typed (hx : ∀ i, E.Typed I (x i)) (hy : ∀ i, E.Typed I (y i))
    (C : Matrix R R (𝓞 K)) (i : R) :
    E.Typed I (coupled C x y i) := by
  intro a b hab
  simp only [coupled,Pi.add_apply,applyRows_typed hx C i hab,hy i hab]

theorem jet_anti (ha : 0 ≤ a) (hd : a ≤ d) :
    jetVisible T I s j g U d ≤ jetVisible T I s j g U a := by
  intro r hr W x hx
  refine (hr W x hx).mono (T.jet_mono _ _ _ ?_)
  have he := ((Strip.le_rect (b:=b) (D:=g) ha).mp le_rfl)
  exact (Strip.le_rect (ha.trans hd)).mpr ⟨he.1,fun k hk => (he.2 k hk).trans hd⟩

theorem common_read {z : X → 𝓞 K} (hz : E.Typed I z)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a+d=2*t)
    (ea : g.hi*a ≤ b.energy) (ed : g.hi*d ≤ b.energy)
    (hf : z ∈ jetVisible T I s j g F a)
    (hr : z ∈ visible (𝓞 K) G d) :
    Middle F G (watch T I s j g E t z) :=
  (watch_interp T s j hz (by constructor <;> norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1)
    ha hd (by linarith : t = _) ea ed).mono ((mem_jet T s j hz).mp hf)
      ((mem_jet T s j hz).mp (jet_of_visible T s j hz hd hr)) le_rfl

#print axioms common_read

end ErdosWoods.Comparison.Orders.Tree.Polar
