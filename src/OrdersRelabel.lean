import OrdersPlant

/-!
# Changing the ambient alphabet of a collection of tests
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

variable {f : Y → X} (hf : E.Local A f)
  (z : Raw K b A q) (x : α → Raw K b A q) (G : μ → Mark K α s)
  (C : α → Circuit K b A q) (T : ν → Output.Request K (α × b))

namespace Raw

def pull (z : Raw K b A q) (hf : E.Local A f) : Raw K b E q where
  val j i := z.val j i ∘ f
  typed j i := (z.typed j i).comp hf

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] in
theorem Uses.pull {z : Raw K b A q} {C : Circuit K b A q}
    {M : s.Leaf → b → b → 𝓞 K} (h : z.Uses M C) :
    (z.pull hf).Uses M (C.pull hf) := by
  intro j i
  simp only [Circuit.terminal_pull,h j i]
  funext y
  simp [inputs,Raw.pull]

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem line_pull (j : s.Leaf) (τ : Gal(K/ℚ)) (D : Band) (t : ℝ) :
    (z.line j τ D t).pull hf = (z.pull hf).line j τ D t := by
  rw [line,line,map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

omit [Finite X] [Nonempty X] in
theorem line_pure (j : s.Leaf) (τ : Gal(K/ℚ)) (D : Band) (t : ℝ) :
    (z.line j τ D t).Pure := by
  simp [line,Test.Pure,Jet.leaf,Win.marker]

end Raw

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype α] in
theorem marks_pull (t : ℝ) :
    (marks x G t).pull hf = marks (fun i => (x i).pull hf) G t := by
  simp only [marks,map_sum,Raw.line_pull]

omit [Finite X] [Nonempty X] [Fintype α] in
theorem marks_pure (t : ℝ) : (marks x G t).Pure := by
  simp only [marks,Test.Pure,Test.all_sum]
  exact fun i _ => Raw.line_pure _ _ _ _ _

namespace Output

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [NumberField K] [Fintype b] [Fintype α] in
theorem pull_requests : (requests C T).pull hf =
    requests (fun i => (C i).pull hf) T := by
  rw [requests,requests,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : values (fun i => (C i).pull hf) = values C ∘ f := by
    funext y k; simp only [values,Function.comp_apply,Circuit.out_pull]
  simp only [ask,Test.tap,Test.pull_run,Cmd.pull]
  congr 2
  exact Tap.ext rfl (congrArg (fun w => (T i).read ∘ w) e.symm) rfl

omit [Finite X] [Nonempty X] [NumberField K] [Fintype b] [Fintype α] in
theorem requests_taps : (requests C T).Taps := by simp [requests,ask,Test.Taps]

#print axioms pull_requests
end Output
end ErdosWoods.Comparison.Orders.Tree
