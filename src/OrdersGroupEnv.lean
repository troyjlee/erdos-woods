import OrdersSweepPanel

/-! # Regrouping independent packets in two arrays -/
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
    (f : β × γ ≃ α) (r : β × ν ≃ R)

def regroup (U : α → Type) : (∀ i, U i) ≃ ((z : β) → (j : γ) → U (f (z,j))) where
  toFun u z j := u (f (z,j))
  invFun u := Equiv.piCongrLeft U f (fun p => u p.1 p.2)
  left_inv u := by
    funext i
    obtain ⟨⟨z,j⟩,rfl⟩ := f.surjective i
    simp
  right_inv u := by
    funext z j
    simp

def sectionMap (U J : α → Type) :
    ((∀ i, U i) × (∀ i, J i)) ≃
      (∀ z : β, (∀ j, U (f (z,j))) × (∀ j, J (f (z,j)))) :=
  (Equiv.prodCongr (regroup f U) (regroup f J)).trans assemble

theorem sectionIso (G : ∀ i, Env (U i)) (B : ∀ i, Env (J i)) :
    ((Env.pi G).prod (Env.pi B)).IsIso
      (Env.pi fun z => (Env.pi fun j => G (f (z,j))).prod (Env.pi fun j => B (f (z,j))))
        (sectionMap f U J) := by
  intro a x y
  refine ⟨fun h z => ⟨fun j => h.1 (f (z,j)),fun j => h.2 (f (z,j))⟩,?_⟩
  intro h
  constructor <;> intro i <;> obtain ⟨⟨z,j⟩,rfl⟩ := f.surjective i
  · exact (h z).1 j
  · exact (h z).2 j

omit [Fintype β] in
theorem sectionAt (G : ∀ i, Env (U i)) (B : ∀ i, Env (J i)) (z : β) :
    ((Env.pi G).prod (Env.pi B)).Local
      ((Env.pi fun j => G (f (z,j))).prod (Env.pi fun j => B (f (z,j))))
        (fun u => (fun j => u.1 (f (z,j)), fun j => u.2 (f (z,j)))) :=
  fun _ _ _ h => ⟨fun j => h.1 (f (z,j)),fun j => h.2 (f (z,j))⟩

omit [NumberField K] in
theorem testPull {p : Y → X} {r : Z → Y} (hp : E.Local A p) (hr : F.Local E r)
    (T : Test K A) : (T.pull hp).pull hr = T.pull (hp.comp hr) := by
  induction T using Test.induct with
  | zero => simp
  | run c _ => cases c <;> simp only [Test.pull_run] <;> rfl
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]

variable [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]

theorem section_cost (P : System K)
    (T : ∀ z : β, Test K ((Env.pi fun j => G (f (z,j))).prod (Env.pi fun j => B (f (z,j))))) :
    P.C.cost (∑ z, (T z).pull (sectionAt f G B z)) = ∑ z, P.C.cost (T z) := by
  have := Cone.costs
  have := bose
  have := profiles
  rw [←P.C_transfer.cost_pi T,←P.C_transfer.cost_iso (sectionIso f G B),map_sum]
  apply congrArg _
  exact sum_congr rfl fun z _ => by rw [testPull];rfl

omit [NumberField K] [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Finite (J i)] [∀ i, Nonempty (J i)]
  in
theorem section_single (T : ∀ i, Test K ((G i).prod (B i))) :
    together (index_map G) T =
      ∑ z, (together (index_map fun j => G (f (z,j))) (fun j => T (f (z,j)))).pull
        (sectionAt f G B z) := by
  simp only [together,map_sum]
  rw [←f.sum_comp,Fintype.sum_prod_type]
  exact sum_congr rfl fun z _ => sum_congr rfl fun j _ => by rw [testPull]

#print axioms section_cost
#print axioms section_single
end Implementation
end ErdosWoods.Comparison.Orders.Tree
