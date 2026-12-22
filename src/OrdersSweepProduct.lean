import OrdersSweepVariance
import OrdersSweepFloor

/-!
# Packet independence for a compiled circuit array
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open NumberField Module OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Real
open scoped Classical Matrix BigOperators



variable {X Y A B : Type}

theorem Swaps.reindex {f : X → A → B} (h : Swaps f) (e : Y ≃ X) :
    Swaps (f ∘ e) := by
  intro i
  obtain ⟨u,h,g⟩ := h i
  let v := e.prodCongr e
  exact ⟨v.trans (u.trans v.symm),fun x => by
    simpa [v] using h (v x),fun x j hj => by
    simpa [v] using g (v x) j hj⟩

theorem Swaps.pi {U : A → Type} (f : ∀ i, U i → B) :
    Swaps (fun x : ∀ i, U i => fun i => f i (x i)) := by
  intro i
  let swap : ((∀ i, U i) × (∀ i, U i)) → ((∀ i, U i) × (∀ i, U i)) :=
    fun x => (Function.update x.1 i (x.2 i),Function.update x.2 i (x.1 i))
  have hinv : Function.Involutive swap := by
    intro x
    simp [swap]
  exact ⟨hinv.toPerm,fun x => by simp [Function.Involutive.toPerm,swap],fun x j hj => by
    simp [Function.Involutive.toPerm,swap,hj]⟩

end ErdosWoods.Comparison.Orders.Tree.Sweep

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q} (C : ∀ i, Implementation (x i))
  {f : ∀ i, X → U i} (hf : ∀ i, A.Local (G i) (f i))


theorem swaps (k : b) :
    Sweep.Swaps (fun z i => (combined C (index_map G) i).out k z) := by
  refine Eq.mp (congrArg Sweep.Swaps ?_) ((Sweep.Swaps.pi (fun i => (C i).C.out k)).reindex assemble)
  funext z i
  exact (congrFun (congrFun (Circuit.out_pull
    (projection (B:=fun i => (C i).B) (index_map G) i) (C i).C) k) z).symm

#print axioms swaps
end Implementation
end ErdosWoods.Comparison.Orders.Tree
