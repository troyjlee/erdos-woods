import OrdersTransparent

/-!
# Sequential composition of transparent costs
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

omit [Finite D] [Nonempty D] [Finite X] [Nonempty X] [Finite Z] [Nonempty Z] in
theorem assoc (A : Env X) (B : Env D) (F : Env Z) :
    (A.prod (B.prod F)).IsIso ((A.prod B).prod F) (Equiv.prodAssoc X D Z).symm :=
  fun _ _ _ => ⟨fun t => ⟨⟨t.1,t.2.1⟩,t.2.2⟩,fun t => ⟨t.1.1,t.1.2,t.2⟩⟩

def sequence (R₀ : Reading L (A.prod B)) (R₁ : Reading L ((A.prod B).prod F)) :
    Reading L (A.prod (B.prod F)) :=
  (R₀.left (fun _ => F) ⊔ R₁).comap fun _ => (Equiv.prodAssoc X D Z).symm

theorem sequence_cost (R₀ : Reading L (A.prod B)) (R₁ : Reading L ((A.prod B).prod F))
    {f : Y → X} (h : E.Local A f) (T : Reading L E) :
    (T.left (fun _ => B.prod F) ⊔ pull (sequence R₀ R₁) h).cost =
    ((T.left (fun _ => B) ⊔ pull R₀ h).left (fun _ => F) ⊔ pull R₁ (liftMap h B)).cost := by
  rw [← Read.cost_comap (.of_forall fun _ => assoc E B F)
    ((T.left (fun _ => B) ⊔ pull R₀ h).left (fun _ => F) ⊔ pull R₁ (liftMap h B))]
  unfold pull sequence Read.left
  rw [Read.comap_comap (.of_forall fun _ => (assoc A B F).local)
    (.of_forall fun _ => liftMap h (B.prod F))]
  rw [Read.comap_sup (.of_forall fun _ => (assoc E B F).local),
    Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_sup (.of_forall fun _ => (assoc E B F).local)]
  have h₀ : (E.prod (B.prod F)).Local ((A.prod B).prod F)
      (fun z => (Equiv.prodAssoc X D Z).symm (Prod.map f id z)) :=
    (assoc A B F).local.comp (liftMap h (B.prod F))
  rw [Read.comap_sup (.of_forall fun _ => h₀)]
  simp only [Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => (assoc E B F).local),
    Read.comap_comap (.of_forall fun _ => liftMap (liftMap h B) F)
      (.of_forall fun _ => (assoc E B F).local)]
  have h₁ : (E.prod (B.prod F)).Local (E.prod B)
      (fun z => ((Equiv.prodAssoc Y D Z).symm z).1) := Env.local_fst.comp (assoc E B F).local
  rw [Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => h₀),
    Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => h₁),
    Read.comap_comap (.of_forall fun _ => liftMap h B)
      (.of_forall fun _ => h₁),sup_assoc]
  rfl

theorem Transparent.seq {R₀ : Reading L (A.prod B)} {R₁ : Reading L ((A.prod B).prod F)}
    (h : Transparent A B R₀ p γ) (k : Transparent (A.prod B) F R₁ q θ) :
    Transparent A (B.prod F) (sequence R₀ R₁) (p+q) (γ+θ) := by
  intro Y _ _ E f hf T
  dsimp only
  rw [sequence_cost]
  obtain ⟨h₁,h₂⟩ := h hf T
  obtain ⟨k₁,k₂⟩ := k (liftMap hf B) (T.left (fun _ => B) ⊔ pull R₀ hf)
  rw [map_add, ← add_assoc, add_add_add_comm p q γ θ,map_add,
    ← add_assoc T.cost]
  exact ⟨(add_le_add h₁ le_rfl).trans k₁,k₂.trans (add_le_add h₂ le_rfl)⟩

end ErdosWoods.Comparison.Orders.Tree.Shadow
