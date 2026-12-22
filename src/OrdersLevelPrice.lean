import OrdersJoinBook

/-! # Price of a common final step sequence for distinct earlier histories -/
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

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}

namespace Method
open Filter Implementation

variable (A₀ : Method β b s) (x : α → Source K b q)
  (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H ρ g : ℝ}
  (O : ν → Output.Request K (α × b)) (Z : System K)

variable (U : α → Book Unit χ)


def fleet (t H : ℝ) := A₀.amount x (Book.join U) S w he O Z t H

theorem capacity_run (L : Steps K D s χ) (t : ℝ) :
    (Book.run L (Book.join U)).capacity S b I t =
      (Book.join fun i => Book.run L (U i)).capacity S b I t := by
  rw [Book.capacity,Book.capacity,Book.run_length]
  have h := Book.collect_join (fun i => Book.run L (U i)) (fun _ z => (S.band z).len)
  exact congrArg (fun a => (Fintype.card b:ℝ) * (I.mass*t*a)) h.symm

theorem fleet_run (L : Steps K D s χ) (t H : ℝ) :
    A₀.amount x (Book.run L (Book.join U)) S w he O Z t H =
      A₀.fleet x S w he O Z (fun i => Book.run L (U i)) t H := by
  simp only [fleet,amount,value,charge,assay,capacity_run,Book.run_marks]

theorem comparison (h₀ : 0 ≤ d) (hd : 3^s.height * d ≤ t) (hH : t ≤ H) (hp : 0 < ρ)
    (hx : Stable β L) (hpaid : ∀ P ∈ L, S.Paid P)
    (hprev : ∀ i, (U i).Before S L) (horder : L.Pairwise S.before) :
    ∀ᶠ g : ℝ in atTop, ∀ w : χ → ℝ, S.Spaced g w → (∀ P ∈ L, S.Covers w he P) →
      ∀ {ν : Type} [Fintype ν] (O : ν → Output.Request K (α × b)), names O D d →
        ∀ Z : System K,
          A₀.fleet x S w he O Z U t H ≤
            A₀.fleet (advance L x) S w he O Z (fun i => Book.run L (U i)) t H +
              A₀.debit H L x + ρ := by
  filter_upwards [A₀.record_many x (Book.join U) S he h₀ hd hH hp
    (fun i => (x i).feeds hx) hpaid (Book.before_join S U hprev) horder] with g hg
  intro w hw hC ν _ O ho Z
  rw [← fleet_run]
  exact hg w hw hC O ho Z

#print axioms comparison
end Method
end ErdosWoods.Comparison.Orders.Tree
