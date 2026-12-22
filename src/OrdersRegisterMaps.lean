import OrdersComparison

/-!
# Projection formulas on the alphabet with both shadow registers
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

open WindowPrice
variable {v : FinPlace K} {κ : ℝ}
  {T V : Test K (A.prod B)} {Q U : Test K ((A.prod E).prod F)}
  {f₀ f₁ δ w : ℝ}

variable {G : Reading L E}


section
omit [Finite X] [Nonempty X] [Finite D] [Nonempty D] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z]

theorem prior (E : Env Y) (F : Env Z) :
    (pool A B E F).Local (A.prod B) (fun z => z.1.1) :=
  Env.local_fst.comp Env.local_fst

theorem recent (B : Env D) : (pool A B E F).Local ((A.prod E).prod F)
    (fun z => ((z.1.1.1,z.1.2),z.2)) :=
  fun _ _ _ h => ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩

theorem digit (A : Env X) (B : Env D) (F : Env Z) :
    (pool A B E F).Local E (fun z => z.1.2) :=
  Env.local_snd.comp Env.local_fst

end

theorem before_eq (V : Reading L (A.prod B)) (G : Reading L E) (Q : Reading L ((A.prod E).prod F)) :
    before V G Q =
    V.comap (B:=fun _ => pool A B E F) (fun _ z => z.1.1) ⊔ G.comap (fun _ z => z.1.2)
      ⊔ Q.comap (fun _ z => ((z.1.1.1,z.1.2),z.2)) := by
  unfold before Read.prod Read.left Read.right pull
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => Env.local_fst)]
  rfl

theorem after_eq (T : Reading L (A.prod B)) (U : Reading L ((A.prod E).prod F)) :
    after T U = U.comap (B:=fun _ => pool A B E F) (fun _ z => ((z.1.1.1,z.1.2),z.2)) ⊔
      T.comap (fun _ z => z.1.1) := by
  unfold after Read.left pull
  rw [Read.comap_sup (.of_forall fun _ => (interchange_ok A B E F).local),
    Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => (interchange_ok A B E F).local),
    Read.comap_comap (.of_forall fun _ => liftMap (Env.local_fst.comp Env.local_fst) B)
      (.of_forall fun _ => (interchange_ok A B E F).local)]
  rfl

theorem before_price [Profiles] (L : ScaledModel v κ) (G : Reading L.series E) :
    before (V.read L) G (Q.read L) =
    (V.pull (prior E F)).read L ⊔ G.comap (fun _ z => z.1.2) ⊔ (Q.pull (recent B)).read L := by
  rw [before_eq, Test.read_pull, Test.read_pull]

theorem after_price [Profiles] (L : ScaledModel v κ) :
    after (T.read L) (U.read L) = (U.pull (recent B) + T.pull (prior E F)).read L := by
  rw [after_eq, Test.read_add, Test.read_pull, Test.read_pull]

#print axioms after_price
end ErdosWoods.Comparison.Orders.Tree.Shadow
