import OrdersEnter

/-!
# Transparent merging of two composite gates
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}


variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {p : Y → X}

open SectorTap
variable {d : Type} [Finite d] {β : Module.Basis d ℤ (𝓞 K)} {r₀ : b → ℝ}
variable {x : Circuit K b A q₁} {y : Circuit K b B q₂}
variable {m₀ : b → b → b → 𝓞 K} {ha : a.η = η}

variable {Z : Type} [Finite Z] [Nonempty Z] {F : Env Z}
variable {γ θ α α' R ℓ : ℝ}

variable (x₁ : Circuit K b (A.prod B) q₁) (x₂ : Circuit K b (A.prod F) q₂)

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] in
theorem takeL (A : Env X) (B : Env Y) (F : Env Z) :
    (A.prod (B.prod F)).Local (A.prod B) (fun w => (w.1,w.2.1)) :=
  fun _ _ _ h => ⟨h.1,h.2.1⟩

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z] in
theorem takeR (A : Env X) (B : Env Y) (F : Env Z) :
    (A.prod (B.prod F)).Local (A.prod F) (fun w => (w.1,w.2.2)) :=
  fun _ _ _ h => ⟨h.1,h.2.2⟩

theorem child_cost (L : ScaledModel v κ)
    (h₁ : Shadow.Transparent A B ((x₁.background H).read L) α γ)
    (h₂ : Shadow.Transparent A F ((x₂.background H).read L) α' θ) :
    Shadow.Transparent A (B.prod F)
      ((((x₁.pull (takeL A B F)).background H).read L) ⊔
       (((x₂.pull (takeR A B F)).background H).read L)) (α+α') (γ+θ) := by
  have he : Shadow.Transparent A (B.prod F) _ (α+α') (γ+θ) :=
    Shadow.Transparent.seq (A:=A) (B:=B) (F:=F) h₁
    (h₂.base (E:=A.prod B) (Env.local_fst (A:=A) (B:=B)))
  unfold Shadow.sequence Shadow.pull Read.left at he
  rw [Read.comap_sup (.of_forall fun _ => (Shadow.assoc A B F).local),
    Read.comap_comap (.of_forall fun _ => Env.local_fst)
      (.of_forall fun _ => (Shadow.assoc A B F).local),
    Read.comap_comap (.of_forall fun _ => Shadow.liftMap Env.local_fst F)
      (.of_forall fun _ => (Shadow.assoc A B F).local)] at he
  rw [background_pull,background_pull,Test.read_pull,Test.read_pull]
  intro V _ _ G f hf t
  exact he hf t

abbrev workspace (B : Env Y) (F : Env Z) (a : Angle) (d : Type) [Finite d] (r₀ : b → ℝ) :=
  (B.prod F).prod (Env.atom a.mid (Box d r₀))

def merge (ha : a.η = η) (m₀ : b → b → b → 𝓞 K)
    (β : Module.Basis d ℤ (𝓞 K)) (r₀ : b → ℝ) :
    Circuit K b (A.prod (workspace B F a d r₀)) (.fork a ha q₁ q₂) :=
  (enter ha (x₁.pull (takeL A B F)) (x₂.pull (takeR A B F)) m₀ β r₀).pull
    (Shadow.assoc A (B.prod F) _).local

abbrev together (m₀ : b → b → b → 𝓞 K) :=
  bilinear (x₁.pull (takeL A B F)) (x₂.pull (takeR A B F)) m₀

theorem merge_cost (ha : a.η = η) (L : ScaledModel v κ)
    (h₁ : Shadow.Transparent A B ((x₁.background H).read L) α γ)
    (h₂ : Shadow.Transparent A F ((x₂.background H).read L) α' θ)
    (ht : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hr : ∀ j, 0 ≤ r₀ j) (hub : ∀ j, r₀ j ≤ R)
    (hx : ∀ z j i, |(β.equivFun (together x₁ x₂ m₀ z j) i : ℝ)| ≤ Real.exp (r₀ j)) :
    Shadow.Transparent A (workspace B F a d (Shadow.wide r₀ ℓ))
      (((merge x₁ x₂ ha m₀ β (Shadow.wide r₀ ℓ)).background H).read L)
      (α+α'+Shadow.amount (Jets.output a) H (Box d (Shadow.wide r₀ ℓ)))
      (γ+θ+Shadow.charge b d (Jets.output a) H R ℓ) := by
  have h : Shadow.Transparent A (B.prod F) _ (α+α') (γ+θ) :=
    child_cost (A:=A) (B:=B) (F:=F) x₁ x₂ L h₁ h₂
  have hk : Shadow.Transparent (A.prod (B.prod F)) _ _ _ _ :=
    Shadow.uniform (c:=Jets.output a) L.series β ht hR hℓ
    (bilinear_typed (x₁.pull (takeL A B F)) (x₂.pull (takeR A B F)) m₀) hr hub hx
  rw [merge,background_pull,Test.read_pull,enter_background]
  intro V _ _ G f hf t
  exact h.seq hk hf t

#print axioms merge_cost
end Circuit
end ErdosWoods.Comparison.Orders.Tree
