import OrdersShadowCharge

/-!
# Uniform base change for finite shadow constructions

A shadow is transparent within a tolerance if it adds a fixed charge
to the cost of every old reading, including readings on an enlarged
space with extra old variables. The tolerance is independent of the
number of old observables.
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

omit [Finite D] [Nonempty D] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem liftMap {f : Y → X} (h : E.Local A f) (B : Env D) :
    E.prod B |>.Local (A.prod B) (Prod.map f id) :=
  fun _ _ _ t => ⟨h t.1,t.2⟩

def pull (R : Reading L (A.prod B)) {f : Y → X} (_ : E.Local A f) :
    Reading L (E.prod B) := R.comap fun _ => Prod.map f id

def Transparent (A : Env X) (B : Env D) (R : Reading L (A.prod B)) (p γ : ℝ) : Prop :=
  ∀ {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y} {f : Y → X}
    (h : E.Local A f) (T : Reading L E),
    let U := T.left (fun _ => B) ⊔ pull R h
    T.cost + Asymptotic.const u p ≤ U.cost ∧
      U.cost ≤ T.cost + Asymptotic.const u (p+γ)

namespace Transparent

variable {R₀ : Reading L (A.prod B)} {R₁ : Reading L ((A.prod B).prod F)}

theorem base (h : Transparent A B R₀ p γ) {f : Y → X} (hf : E.Local A f) :
    Transparent E B (pull R₀ hf) p γ := by
  intro Z _ _ F g hg T
  have ho := h (hf.comp hg) T
  have he : pull (pull R₀ hf) hg = pull R₀ (hf.comp hg) := by
    unfold pull
    rw [Read.comap_comap (.of_forall fun _ => liftMap hf B) (.of_forall fun _ => liftMap hg B)]
    rfl
  rw [he]
  exact ho

theorem empty (L : Series u) (A : Env X) (B : Env D) :
    Transparent A B (L:=L) ⊥ 0 0 := by
  intro Y _ _ E f hf T
  simp [pull,Read.comap_bot (.of_forall fun _ => liftMap hf B),Read.cost_left]

theorem estimate (h : Transparent A B R₀ p γ) (T : Reading L A) :
    let U := T.left (fun _ => B) ⊔ R₀
    T.cost + Asymptotic.const u p ≤ U.cost ∧
      U.cost ≤ T.cost + Asymptotic.const u (p+γ) := by
  have ht := h Env.local_id T
  have he : pull R₀ Env.local_id = R₀ := by
    unfold pull
    exact Read.comap_id R₀
  rw [he] at ht
  exact ht

end Transparent
end ErdosWoods.Comparison.Orders.Tree.Shadow
