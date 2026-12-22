import OrdersTreeFee

/-!
# Prepared packets

All inputs live on an arbitrary common context. The output is an
integral circuit on its product with a finite register space.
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

open Real (exp log)
variable {d : Type} [Fintype d] {β : Module.Basis d ℤ (𝓞 K)}
variable {h ℓ R R₁ R₂ : ℝ} {m₀ : b → b → b → 𝓞 K}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {B : Env Y} {F : Env Z}
variable {x : s.Leaf → b → X → 𝓞 K} {g : s.Leaf → ℝ}

def SameTable (m₀ : b → b → b → 𝓞 K) :
    ∀ {s I} {q : Direction η s I}, Circuit K b A q → Prop
  | _,_,_,.leaf _ _ => True
  | _,_,_,.fork u v _ _ m => SameTable m₀ u ∧ SameTable m₀ v ∧ m=m₀

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype b] in
theorem SameTable.pull {f : Y → X} (h : C.SameTable m₀)
    (hf : B.Local A f) : (C.pull hf).SameTable m₀ := by
  induction C with
  | leaf => trivial
  | fork _ _ _ _ _ h₁ h₂ => exact ⟨h₁ h.1,h₂ h.2.1,h.2.2⟩

omit [NumberField K] [Finite X] [Nonempty X] [Finite G] in
theorem SameTable.checks {φ : b → 𝓞 K →+ G} (h : C.SameTable m₀)
    (hm : Correct φ m₀) : C.Checks φ := by
  induction C with
  | leaf => trivial
  | fork _ _ _ _ _ h₁ h₂ => exact ⟨h₁ h.1,h₂ h.2.1,h.2.2.symm ▸ hm⟩

structure Prepared (C : Circuit K b (A.prod B) q) (x : s.Leaf → b → X → 𝓞 K)
    (β : Module.Basis d ℤ (𝓞 K)) (m₀ : b → b → b → 𝓞 K)
    (R ℓ bound : ℝ) : Prop where
  table : C.SameTable m₀
  terminals : ∀ j i w, C.terminal j i w = x j i w.1
  short : ∀ z, Short β (fun i => C.out i z) bound
  uniform : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {H : ℝ}, 0 ≤ H →
    ∃ p : ℝ, Shadow.Transparent A B ((C.background H).read L) p
      (gates s * tariff b d H R ℓ)

theorem start (x : b → X → 𝓞 K) (tx : ∀ i, A.Typed I (x i))
    (hx : ∀ z, Short β (fun i => x i z) h) (hm : I.mass = η^2/100) (R ℓ : ℝ) (B : Env Y) :
    Prepared (.leaf (hm:=hm) (fun i w => x i w.1)
      (fun i => (tx i).comp Env.local_fst) : Circuit K b (A.prod B) (.leaf I hm))
      (fun _ => x) β m₀ R ℓ h := by
  refine ⟨trivial,fun _ _ _ => rfl,fun w => hx w.1,?_⟩
  intro v κ L H _
  refine ⟨0,?_⟩
  rw [gates,Nat.cast_zero,zero_mul]
  change Shadow.Transparent A B ((record _ _).read L) 0 0
  rw [read_record]
  exact Shadow.Transparent.empty L.series A B

end Circuit
end ErdosWoods.Comparison.Orders.Tree
