import OrdersTransparentSum

/-!
# Integral register costs after arbitrary admissible changes of variables
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Shadow
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal Cone ProbeCalculus SectorTap
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {D X : Type} [Finite D] [Nonempty D] [Finite X] [Nonempty X]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {A : Env X} {B : Env D}
variable {c : Cut} {J S : Type} [Fintype J] [Finite S]
variable {H R ℓ ε : ℝ} {r : J → ℝ}
variable {b : Module.Basis S ℤ (𝓞 K)}
variable {f : X → J → 𝓞 K}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {E : Env Y} {F : Env Z} {p q γ θ : ℝ}

variable [Fact (¬ CountableInterFilter u.toFilter)]

theorem pull_gap (L : Series u) (b : Module.Basis S ℤ (𝓞 K)) (tf : A.Typed c.I f)
    {g : Y → X} (h : E.Local A g) :
    pull (signal (shadowEnv A c S r) L c H (gap b f)) h =
      signal (shadowEnv E c S r) L c H (gap b (f ∘ g)) := by
  apply le_antisymm
  · refine Read.le_iff.mpr fun W w hw => ?_
    have ha := hw.assigns
    have ht := liftMap h (Env.atom c.J (Box S r))
    exact (World.sees_comap (.of_forall fun _ => ht)).mpr
      ⟨ha,(sees_signal (gap_typed b tf)).mpr ⟨ha.map (.of_forall fun _ => ht),
        ((sees_signal (gap_typed b (tf.comp h))).mp hw).2⟩⟩
  · refine Read.le_iff.mpr fun W w hw => ?_
    obtain ⟨ha,he⟩ := (World.sees_comap
      (.of_forall fun _ => liftMap h (Env.atom c.J (Box S r)))).mp hw
    exact (sees_signal (gap_typed b (tf.comp h))).mpr
      ⟨ha,((sees_signal (gap_typed b tf)).mp he).2⟩

theorem uniform (L : Series u) (b : Module.Basis S ℤ (𝓞 K))
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hf : A.Typed c.I f) (hr : ∀ j, 0 ≤ r j) (hub : ∀ j, r j ≤ R)
    (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ exp (r j)) :
    Transparent A (Env.atom c.J (Box S (wide r ℓ)))
      (signal (shadowEnv A c S (wide r ℓ)) L c H (gap b f))
      (amount c H (Box S (wide r ℓ))) (charge J S c H R ℓ) := by
  intro Y _ _ E g h T
  dsimp only
  rw [pull_gap L b hf h]
  exact ⟨lower T b ht (hf.comp h),
    upper T b ht hR hℓ (hf.comp h) hr hub fun z => hx (g z)⟩

#print axioms uniform
end ErdosWoods.Comparison.Orders.Tree.Shadow
