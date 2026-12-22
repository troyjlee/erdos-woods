import OrdersAssay

/-!
# Net packet prices and reindexing by a product of independent inputs
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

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
  (M : μ → Mark K α s) (O : ν → Output.Request K (α × b))
  {d e H : ℝ}

def charge (P : System K) (t H a : ℝ) :=
  net P (base C hf H) (assay C hf M O t H) a

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem pull_base {g : Y → X} (hg : E.Local A g) (H : ℝ) :
    (base C hf H).pull (Shadow.liftMap hg (shadow C)) =
      base C (fun j => (hf j).comp hg) H := by
  rw [base,base,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Circuit.background_pull]
  exact congrArg (fun B => B.background H)
    (Circuit.pull_pull (projection (B:=fun j => (C j).B) hf i)
      (Shadow.liftMap hg (shadow C)) (C i).C)

theorem charge_iso {g : Y ≃ X} (hg : E.IsIso A g)
    (P : System K) (t H a : ℝ) :
    charge C (fun j => (hf j).comp hg.local) M O P t H a =
      charge C hf M O P t H a := by
  have := Cone.costs
  have := bose
  have := profiles
  have hg' : (E.prod (shadow C)).IsIso (A.prod (shadow C))
      (Equiv.prodCongr g (Equiv.refl _)) :=
    fun i _ _ => and_congr (hg i _ _) Iff.rfl
  rw [charge,charge,net,net,←pull_base C hf hg.local,←pull_core C hf M O hg.local]
  exact congrArg₂ (·-·)
    (congrArg₂ (·-·) (P.C_transfer.cost_iso hg' _) (P.C_transfer.cost_iso hg' _)) rfl

omit [∀ i, Nonempty (U i)] [∀ i, Finite (U i)] in
theorem index_map (G : ∀ i, Env (U i)) (i : α) :
    (Env.pi G).Local (G i) (fun x => x i) := fun _ _ _ h => h i

def value (P : System K) (t H a : ℝ) : ℝ :=
  charge C (index_map G) M O P t H a

variable (B : ∀ i : α, Env (U i))
  {J : α → Type} [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
  (D : ∀ i, Env (J i))

def assemble : (((i : α) → U i) × ((i : α) → J i)) ≃ ((i : α) → U i × J i) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ i, Nonempty (U i)] [∀ i, Finite (U i)] [∀ i, Nonempty (J i)]
    [∀ i, Finite (J i)] in
theorem assemble_iso : ((Env.pi B).prod (Env.pi D)).IsIso
    (Env.pi fun i => (B i).prod (D i)) assemble :=
  fun _ _ _ => ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

#print axioms charge_iso
end Implementation
end ErdosWoods.Comparison.Orders.Tree
