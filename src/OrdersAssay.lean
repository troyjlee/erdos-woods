import OrdersImplementation

/-!
# Output tests in the presence of several markers and backgrounds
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

omit [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] [Finite Z] [Nonempty Z] [Fintype b]
  [NumberField K] in
theorem Circuit.pull_pull {f : Y → X} {g : Z → Y} (hf : E.Local A f) (hg : F.Local E g)
    (C : Circuit K b A q) : (C.pull hf).pull hg = C.pull (hf.comp hg) := by
  induction C with
  | leaf => rfl
  | fork _ _ _ _ _ h₁ h₂ =>
    simp only [Circuit.pull,h₁,h₂]
    rfl

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
  {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q} (C : ∀ i, Implementation (x i))
  {f : ∀ i, X → U i} (hf : ∀ i, A.Local (G i) (f i))
  (M : μ → Mark K α s) (O : ν → Output.Request K (α × b))
  {d e H : ℝ}

def raw (i : α) : Raw K b (A.prod (shadow C)) q :=
  ((x i).pull (hf i)).pull Env.local_fst

def assay (t H : ℝ) : Test K (A.prod (shadow C)) :=
  marks (raw C hf) M t + Output.requests (combined C hf) O + base C hf H

omit [Finite X] [Nonempty X] in
theorem base_taps (H : ℝ) : (base C hf H).Taps := by
  simp only [base,Test.Taps,Test.all_sum]
  exact fun i _ => Circuit.background_taps _ _

omit [Finite X] [Nonempty X] in
theorem assay_pure (t H : ℝ) : (assay C hf M O t H).Pure := by
  rw [assay,Test.Pure,Test.all_add,Test.all_add]
  exact ⟨⟨marks_pure _ _ _, (Output.requests_taps _ _).pure⟩,(base_taps _ _ _).pure⟩

omit [Finite X] [Nonempty X] in
theorem retain_bg (H : ℝ) (i : α) :
    (combined C hf i).background H ≤ base C hf H :=
  Finset.single_le_sum (f:=fun j => (combined C hf j).background H)
    (fun _ _ => zero_le) (Finset.mem_univ i)

omit [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] in
theorem pull_core {g : Y → X} (hg : E.Local A g) (t H : ℝ) :
    (assay C hf M O t H).pull (Shadow.liftMap hg (shadow C)) =
      assay C (fun j => (hf j).comp hg) M O t H := by
  rw [assay,assay,map_add,map_add,marks_pull,Output.pull_requests]
  have hc (i) :
      (combined C hf i).pull (Shadow.liftMap hg (shadow C)) =
        combined C (fun j => (hf j).comp hg) i := by
    exact Circuit.pull_pull (projection (B:=fun j => (C j).B) hf i) (Shadow.liftMap hg (shadow C)) (C i).C
  rw [show (fun i => (combined C hf i).pull (Shadow.liftMap hg (shadow C))) =
    combined C (fun j => (hf j).comp hg) from funext hc]
  simp only [base,map_sum,←Circuit.background_pull,hc]
  rfl

#print axioms assay_pure
end Implementation
end ErdosWoods.Comparison.Orders.Tree
