import OrdersNetPrice
import OrdersExtensionMarks

/-!
# Updating an independent family in a common ambient alphabet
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
  {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q}
  (C : ∀ i, Implementation (x i))
  (P : Operation K D s χ) (N : ∀ i, Implementation (P.extend (x i)))
  (S : Cells K s χ) (w : χ → ℝ) {ε : ℝ} (he : 0 ≤ ε)
  (M : μ → Mark K α s) (O : ν → Output.Request K (α × b))
  {d e H : ℝ}

abbrev digits (P : Operation K D s χ) (α b : Type) [Fintype α] [Fintype b]
    (q : Direction η s I) :=
  Env.pi fun _ : α => P.env b q

omit [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] in
theorem augmented (G : ∀ i, Env (U i)) (q : Direction η s I) (b : Type) [Fintype b] (i : α) :
    ((Env.pi G).prod (digits P α b q)).Local ((G i).prod (P.env b q))
      (fun z => (z.1 i,z.2 i)) := fun _ _ _ h => ⟨h.1 i,h.2 i⟩

abbrev common := pool (Env.pi G) (shadow C) (digits P α b q) (shadow N)

def original (i : α) : Raw K b (common C P N) q :=
  (raw C (index_map G) i).pull (prior _ _)

def revised (i : α) : Raw K b (common C P N) q :=
  (raw N (augmented P G q b) i).pull (recent _)

def firstCircuit (i : α) : Circuit K b (common C P N) q :=
  (combined C (index_map G) i).pull (prior _ _)

def secondCircuit (i : α) : Circuit K b (common C P N) q :=
  (combined N (augmented P G q b) i).pull (recent _)

def shared (M : μ → Mark K α s) (t H : ℝ) : Test K (common C P N) :=
  joint (base C (index_map G) H) (assay N (augmented P G q b) M O t H)

theorem separate (a : α) (h : P.enabled (x a)) :
    Separates P.place (fun j => (P.reg j).labels) P.r
      (original C P N a) (revised C P N a) :=
  fun _ _ z w hx => P.enabled_at h (z.1.1.1 a,z.1.2 a) (w.1.1.1 a,w.1.2 a) hx

theorem prior_bg (t H : ℝ) (a : α) :
    (firstCircuit C P N a).background H ≤ shared C P N O M t H := by
  unfold firstCircuit shared joint
  rw [Circuit.background_pull]
  refine le_trans ?_ le_add_self
  obtain ⟨z,hz⟩ := exists_add_of_le (retain_bg C (index_map G) H a)
  rw [hz,map_add]
  exact le_self_add

theorem next_le (t H : ℝ) :
    marks (revised C P N) M t + Output.requests (secondCircuit C P N) O +
        (base N (augmented P G q b) H).pull (recent (shadow C)) ≤ shared C P N O M t H := by
  unfold shared joint assay
  rw [map_add,map_add,marks_pull,Output.pull_requests]
  exact le_self_add

theorem next_bg (t H : ℝ) (a : α) :
    (secondCircuit C P N a).background H ≤ shared C P N O M t H := by
  unfold secondCircuit
  rw [Circuit.background_pull]
  refine le_trans ?_ (le_trans le_add_self (next_le C P N M O t H))
  obtain ⟨z,hz⟩ := exists_add_of_le (retain_bg N (augmented P G q b) H a)
  rw [hz,map_add]
  exact le_self_add

#print axioms next_bg
end Implementation
end ErdosWoods.Comparison.Orders.Tree
