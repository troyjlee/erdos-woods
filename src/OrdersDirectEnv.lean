import OrdersGroupPrice

/-! # Independent charges on complementary subalphabets -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Real Sweep Finset
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X Y Z : Type}
variable {b : Type} [Fintype b] {A : Env X} {E : Env Y} {F : Env Z}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u H N : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
variable {α R β γ ν χ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype R] [Fintype ν]
namespace Implementation
open Shadow

variable {U J : α → Type} {G : ∀ i, Env (U i)} {B : ∀ i, Env (J i)}
    {γ' ν' : Type} [Fintype γ'] [Fintype ν']
    (f : γ ⊕ γ' ≃ α) (r : ν ⊕ ν' ≃ R)

abbrev subEnv (G : ∀ i, Env (U i)) (B : ∀ i, Env (J i)) (g : γ → α) :=
  (Env.pi fun j => G (g j)).prod (Env.pi fun j => B (g j))

theorem subLocal (G : ∀ i, Env (U i)) (B : ∀ i, Env (J i)) (g : γ → α) :
    ((Env.pi G).prod (Env.pi B)).Local (subEnv G B g)
      (fun x => (fun i => x.1 (g i),fun i => x.2 (g i))) :=
  fun _ _ _ h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩

def halves (U : α → Type) : (∀ i, U i) ≃
    ((∀ i, U (f (.inl i))) × (∀ i, U (f (.inr i)))) :=
  (Equiv.piCongrLeft U f).symm.trans (Equiv.sumPiEquivProdPi _)

def splitMap (U J : α → Type) :=
  (Equiv.prodCongr (halves f U) (halves f J)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem splitIso (G : ∀ i, Env (U i)) (B : ∀ i, Env (J i)) :
    ((Env.pi G).prod (Env.pi B)).IsIso
      ((subEnv G B (fun i => f (.inl i))).prod (subEnv G B (fun i => f (.inr i))))
      (splitMap f U J) := by
  intro a x y
  refine ⟨fun h => ⟨subLocal G B (fun i => f (.inl i)) h,
    subLocal G B (fun i => f (.inr i)) h⟩,?_⟩
  intro h
  constructor <;> intro i <;> obtain ⟨j|j,rfl⟩ := f.surjective i
  · exact h.1.1 j
  · exact h.2.1 j
  · exact h.1.2 j
  · exact h.2.2 j

variable [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
theorem split_cost (P : System K)
    (L : Test K (subEnv G B (fun i => f (.inl i))))
    (R : Test K (subEnv G B (fun i => f (.inr i)))) :
    P.C.cost (L.pull (subLocal G B (fun i => f (.inl i))) + R.pull (subLocal G B (fun i => f (.inr i)))) =
      P.C.cost L + P.C.cost R := by
  have := Cone.costs
  have := bose
  have := profiles
  rw [←P.C_transfer.cost_prod L R,←P.C_transfer.cost_iso (splitIso f G B),map_add,
    testPull,testPull]
  rfl

omit [NumberField K] [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (J i)]
  [∀ i, Nonempty (J i)] in
theorem together_sum (T : ∀ i, Test K ((G i).prod (B i))) :
    together (index_map G) T =
      (together (index_map _) (fun i => T (f (.inl i)))).pull
        (subLocal G B (fun i => f (.inl i))) +
      (together (index_map _) (fun i => T (f (.inr i)))).pull
        (subLocal G B (fun i => f (.inr i))) := by
  simp only [together,map_sum]
  rw [←f.sum_comp,Fintype.sum_sum_type]
  congr 1 <;> exact sum_congr rfl fun i _ => by rw [testPull]

#print axioms split_cost
end Implementation
end ErdosWoods.Comparison.Orders.Tree
