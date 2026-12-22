import OrdersC4Level
import OrdersRawCeiling
import OrdersPrefixShape

/-! # Disaggregation of a joint charge for independent packets -/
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

  (B : α → Book Unit χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H : ℝ}


theorem independent_cost (T : ∀ i, Test K ((G i).prod (C i).B)) (Z : System K) :
    Z.C.cost (together (index_map G) T) = ∑ i, Z.C.cost (T i) := by
  have := Cone.costs
  have := bose
  have := profiles
  let h := assemble_iso G (fun i => (C i).B)
  rw [← Z.C_transfer.cost_pi T,← Z.C_transfer.cost_iso h]
  rw [map_sum,together]
  apply congrArg _
  refine Finset.sum_congr rfl fun i _ => ?_
  induction T i using Test.induct2 with
  | zero => simp
  | tap => simp only [Test.tap, Test.pull_run, Cmd.pull]; rfl
  | win => simp only [Test.win, Test.pull_run, Cmd.pull]; rfl
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]

def source {z : Raw K b A q} (L : Implementation z) : Raw K b (A.prod L.B) q :=
  z.pull Env.local_fst

theorem isolated (t : ℝ) :
    marks (raw C (index_map G)) ((Book.join B).family S w he) t =
      together (index_map G) (fun i =>
        (source (C i)).solo ((B i).family S w he) t) := by
  let f (i : α) (j : χ) :=
    (raw C (index_map G) i).line (S.leaf j) (S.label j) (S.physical w he j) t
  refine (Book.collect_join B f).trans ?_
  rw [together]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Raw.solo,marks_pull]
  rfl

theorem isolated_base (H : ℝ) :
    base C (index_map G) H = together (index_map G) (fun i => (C i).C.background H) := by
  rw [base,together]
  exact Finset.sum_congr rfl fun _ _ => Circuit.background_pull _ _

#print axioms independent_cost
end Implementation
end ErdosWoods.Comparison.Orders.Tree
