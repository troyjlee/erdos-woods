import OrdersSolo

/-!
# Reading every output with a common prefix depth

The two families of projections are legal simultaneous requests for
all schedules with the given residue support.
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

  (B : α → Book Unit χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H : ℝ}


def sample (α b : Type) (K : Type) [Field K] (n : ℕ) (d : ℝ) (u : α → ℝ) :
    (α × b) ⊕ (α × b) → Output.Request K (α × b) :=
  Sum.elim (fun z => ⟨LinearMap.proj z,d,n⟩) (fun z => ⟨LinearMap.proj z,u z.1,0⟩)

omit [Fintype α] [Fintype b] [NumberField K] in
theorem sample_names {n : ℕ} {u : α → ℝ} (hu : ∀ i, u i ≤ d)
    (hn : ∃ r, n ∣ D^r) : Method.names (sample α b K n d u) D d := by
  constructor
  · rintro (z|z)
    · exact le_rfl
    exact hu z.1
  · rintro (z|z)
    · exact Or.inr hn
    exact Or.inl rfl

variable (n : ℕ) (u : α → ℝ)

theorem reads :
    Output.requests (combined C (index_map G)) (sample α b K n d u) =
      together (index_map G) (fun i => (C i).C.bothTaps n d (u i)) := by
  rw [Output.requests,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [together,Circuit.bothTaps,Circuit.frontTap,Circuit.literal,map_add,map_sum,
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Output.ask,sample,Sum.elim_inl,Test.tap,Test.pull_run,Cmd.pull,
      Tap.pull]
    congr 2
    apply Tap.ext
    · rfl
    · funext z
      change (combined C (index_map G) i).out j z = _
      erw [combined,Circuit.out_pull]
    · rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Output.ask,sample,Sum.elim_inr,Test.tap,Test.pull_run,Cmd.pull,
      Tap.pull]
    congr 2
    apply Tap.ext
    · rfl
    · funext z
      change (combined C (index_map G) i).out j z = _
      erw [combined,Circuit.out_pull]
    · rfl

theorem reads_assay (t H : ℝ) :
    assay C (index_map G) ((Book.join B).family S w he) (sample α b K n d u) t H =
      together (index_map G) (fun i =>
        Raw.test (C i).C (source (C i)) ((B i).family S w he) n H t d (u i)) := by
  rw [assay,isolated,reads,isolated_base]
  simp only [together,Raw.test,map_add,Finset.sum_add_distrib]
  rfl

def individual {z : Raw K b A q} (C : Implementation z) (B : Book Unit χ)
    (Z : System K) (t H d u : ℝ) :=
  net Z (C.C.background H) (Raw.test C.C (source C) (B.family S w he) n H t d u)
    (B.capacity S b I t)

theorem sample_cost (Z : System K) (t H d : ℝ) :
    value C ((Book.join B).family S w he) (sample α b K n d u) Z t H
      ((Book.join B).capacity S b I t) =
      ∑ i, individual S w he n (C i) (B i) Z t H d (u i) := by
  rw [value,charge,net,reads_assay,isolated_base]
  erw [independent_cost C,independent_cost C]
  have h : (Book.join B).length S = ∑ i,(B i).length S :=
    Book.collect_join B fun _ z => (S.band z).len
  simp only [individual,net,Book.capacity,h,Finset.mul_sum,Finset.sum_sub_distrib]

#print axioms sample_cost
end Implementation
end ErdosWoods.Comparison.Orders.Tree
