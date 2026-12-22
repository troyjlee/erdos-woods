import OrdersRelabel

/-!
# Passing the marker tests through a single operation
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

namespace Operation
variable (P : Operation K D s χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) (M : μ → Mark K α s)

def newMarks (α : Type) (z : α × P.cells) : Mark K α s :=
  ⟨z.1,S.leaf z.2,S.label z.2,S.physical w he z.2⟩

def additional : μ ⊕ (α × P.cells) → Mark K α s :=
  Sum.elim M (P.newMarks S w he α)

omit [Finite X] [Nonempty X] in
theorem additional_split (x : α → Raw K b A q) (t : ℝ) :
    marks x (P.additional S w he M) t =
      marks x M t + marks x (P.newMarks S w he α) t := by
  rw [marks,Fintype.sum_sum_type]
  rfl

omit [Finite X] [Nonempty X] in
theorem contains_old (x : α → Raw K b A q) (t : ℝ) :
    marks x M t ≤ marks x (P.additional S w he M) t := by
  rw [additional_split]
  exact le_self_add

omit [Finite X] [Nonempty X] in
theorem contains_new (x : α → Raw K b A q) (t : ℝ) (a : α)
    {j : s.Leaf} {B : Band} {τ : Gal(K/ℚ)} (z : χ) (hz : z ∈ P.cells)
    (hj : S.leaf z = j) (hτ : S.label z = τ) (hB : S.physical w he z = B) :
    (x a).line j τ B t ≤ marks x (P.additional S w he M) t := by
  subst j τ B
  rw [additional_split]
  refine le_trans ?_ le_add_self
  let f := P.newMarks S w he α
  exact Finset.single_le_sum (f:=fun i =>
    (x (f i).packet).line (f i).leaf (f i).label (f i).band t)
      (fun _ _ => zero_le) (Finset.mem_univ (a,⟨z,hz⟩))

def Below (κ t : ℝ) :=
  ∀ z ∈ P.cells, (S.physical w he z).hi * t ≤ κ * Real.log P.place.step

omit [Finite X] [Nonempty X] in
theorem active {x : α → Raw K b A q} {T : Test K A}
    (h : S.Covers w he P) (hb : P.Below S w he κ t)
    (hT : marks x (P.additional S w he M) t ≤ T) (a : α) :
    Fresh P.place κ t (fun j => (P.reg j).labels) (x a) T := by
  intro j τ hτ
  obtain ⟨F,hF,hx⟩ := Cells.obtain_cover h hτ
  refine ⟨F,hF,fun r hr => ?_,fun r hr => ?_⟩
  · obtain ⟨z,hz,_,_,rfl⟩ := hx r hr
    exact hb z hz
  · obtain ⟨z,hz,hl,hg,hb⟩ := hx r hr
    exact (P.contains_new S w he M x t a z hz hl hg hb).trans hT

#print axioms active
end Operation
end ErdosWoods.Comparison.Orders.Tree
