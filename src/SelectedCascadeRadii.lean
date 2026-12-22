import SelectedCascadeRewire
import OAI.NumberTheory.Beal.PowerPrice.Zoom

/-!
# Joint sensor states

The first state drops all penalty weights at once. The second state
drops the same weights, and specializes the deformation parameter to one.
Taking the initial penalty proportional to κ/(1+q) leaves the suppression
on every power independent of q. We normalize the scalar radius parameter
separately at each channel by the square root of its mass, so all penalty
estimates can use the same α.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice Filter Topology

namespace Beam
variable {K A S J : Type} [Field K] [NumberField K] [Field A] [Fintype S]
  {e : K →+* A} {P : Gauss.System e} {ι : S → Type} [∀ s, Fintype (ι s)]

variable (X : Type) (Q : ∀ s, ι s → ℝ) (m : S → ℝ) (α : ℝ)
  {b κ q : ℝ} (hb : 0 < b) (hk : 0 < κ) (hq : 0 ≤ q)
  (D : ℝ) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ)

def state : Shift K (Var X ι) where
  t := κ/b
  ht := div_pos hk hb
  q := q
  hq := hq
  w := PowerPrice.extend X (PowerPrice.wt Q b) (charges m α b (κ/(1+q)))
  first σ := fun
    | none => κ/b * D
    | some i => PowerPrice.extend X (PowerPrice.wt (Q + κ • ρ σ) b) 0 i
  second _ := PowerPrice.extend X (PowerPrice.wt Q b) 0

omit [NumberField K] [Fintype S] [∀ s, Fintype (ι s)] in
theorem radius (σ : K →+* ℂ) :
    (state X Q m α hb hk hq D ρ).radius σ =
      fun
      | none => D
      | some (.inl ⟨s,i⟩) => ρ σ s i
      | some (.inr ⟨s,k⟩) => -b * pen (m s * exp (-2*α)) b k.val := by
  funext p
  rcases p with (_ | ⟨s,i⟩ | ⟨s,k⟩) <;>
    simp [state,Shift.radius,Cascade.extend,PowerPrice.extend,PowerPrice.wt,charges] <;>
    field_simp <;> ring

variable {X : Type} [Fintype X] [Nonempty X] (R : Rig A X ι)

structure Wire where
  score : ∀ s, ι s → ℝ
  pull : Rewire R.trial (Var X ι)
  direct : ∀ {b : ℝ}, 0 < b → ∀ f,
    pull.Lifts (PowerPrice.extend X (PowerPrice.wt Q b) f)
      (PowerPrice.extend X (PowerPrice.wt score b) f)
  inverse : ∀ {b : ℝ}, 0 < b → ∀ f,
    pull.reverse.Lifts (PowerPrice.extend X (PowerPrice.wt score b) f)
      (PowerPrice.extend X (PowerPrice.wt Q b) f)

/-- All geometric and archimedean data needed for the empirical bound. -/
def Ready (P : Gauss.System e) (hb : 0 < b) (hk : 0 < κ)
    (B : (K →+* ℂ) → Body P.cold.lab X) (a : ℝ) : Prop :=
  ∃ (D : ℝ) (ρ : (K →+* ℂ) → ∀ s, ι s → ℝ)
      (W : Wire Q R) (Q' : Deform K W.pull.trial) (M : (K →+* ℂ) → ℝ)
      (J : Type) (_jj : Fintype J) (_nj : Nonempty J) (tw : J → Twist A (Var X ι)),
    (𝔼 σ, M σ) ≤ b * a ∧
    ∀ q : ℝ, ∀ hq : 0 ≤ q,
      Q'.Offers P (state X W.score m α hb hk hq D ρ) B ∧
      Q'.Costed e (state X W.score m α hb hk hq D ρ) M tw

theorem prepare [Fintype J] [Nonempty J] {B : (K →+* ℂ) → Body P.cold.lab X}
    {a : ℝ} (W : Wire Q R) (Q' : Deform K W.pull.trial) {M : (K →+* ℂ) → ℝ}
    (tw : J → Twist A (Var X ι)) (hM : (𝔼 σ, M σ) ≤ b * a)
    (ho : Q'.Offers P (state X W.score m α hb hk (le_refl 0) D ρ) B)
    (hc : Q'.Costed e (state X W.score m α hb hk (le_refl 0) D ρ) M tw) :
    Ready Q m α R P hb hk B a := by
  refine ⟨D,ρ,W,Q',M,J,‹_›,‹_›,tw,hM,fun q hq => ⟨ho,?_⟩⟩
  intro τ z hz
  apply hc τ z
  rw [radius] at hz ⊢
  exact hz

end Beam
end ErdosWoods.Comparison.Orders.Cascade
