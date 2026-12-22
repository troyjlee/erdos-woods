import OrdersInexpensive

/-!
# Uniform costs for the canonical packet implementation

The bound holds simultaneously for arbitrary systems and for every
family of compatible output requests. Neither the local model nor the
requests occur in the required frequency gap.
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

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}

namespace Method
open Filter Implementation

variable (A₀ : Method β b s) (x : α → Source K b q)
  (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε) {d H ρ g : ℝ}
  (O : ν → Output.Request K (α × b)) (Z : System K)


def amount (t H : ℝ) :=
  value (fun i => A₀.plan (x i)) (B.family S w he) O Z t H (B.capacity S b I t)

def waste (H : ℝ) := ∑ i, A₀.loss (x i) H

def names (D : ℕ) (d : ℝ) :=
  (∀ i, (O i).level ≤ d) ∧ ∀ i, (O i).m = 0 ∨ ∃ n, (O i).m ∣ D^n

omit [Nonempty X] in
theorem _root_.ErdosWoods.Comparison.Orders.Tree.Implementation.assay_fee
    {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    {G : ∀ i, Env (U i)} {z : ∀ i, Raw K b (G i) q} (C : ∀ i, Implementation (z i))
    {f : ∀ i, X → U i} (hf : ∀ i, A.Local (G i) (f i))
    (M : μ → Mark K α s) (O : ν → Output.Request K (α × b)) (t H : ℝ) :
    (assay C hf M O t H).fee = (marks (raw C hf) M t).fee := by
  rw [assay,map_add,map_add,(base_taps C hf H).fee,
    (Output.requests_taps _ _).fee,add_zero,add_zero]

theorem record (h₀ : 0 ≤ d) (hd : 3^s.height * d ≤ t) (hH : t ≤ H) (hp : 0 < ρ)
    (hx : ∀ i, P.enabled (x i).signal) (hpaid : S.Paid P)
    (hprev : ∀ i, ∀ z ∈ P.cells, S.pos z < S.pos (B.spot i)) :
    ∀ᶠ g : ℝ in atTop, ∀ w : χ → ℝ, S.Spaced g w → S.Covers w he P →
      ∀ {ν : Type} [Fintype ν] (O : ν → Output.Request K (α × b)), names O D d →
        ∀ Z : System K,
          A₀.amount x B S w he O Z t H ≤
            A₀.amount (fun i => (x i).extend P) (B.add P) S w he O Z t H +
              A₀.waste x H + A₀.waste (fun i => (x i).extend P) H + ρ := by
  let C := fun i => A₀.plan (x i)
  let N := fun i => A₀.plan ((x i).extend P)
  let G := fun i => (x i).env
  filter_upwards [B.inexpensive S he P (raw C (index_map G)) t hp hprev] with g hg
  intro w hw hcover ν _ O ho Z
  obtain ⟨κ,e,hk,hb,hn,hs,hfee⟩ := hg w hw
  have hc := operation_price C P N S w he (B.family S w he) O
    (fun i => (A₀.spec _).matrix.trans (A₀.spec _).matrix.symm)
    (fun i => (A₀.spec _).table.trans (A₀.spec _).table.symm)
    hx hcover hb h₀ hd hH hn hs ho.1 ho.2 hk hpaid Z (B.capacity S b I t)
  rw [assay_fee] at hc
  have h₁ : (∑ i, (C i).loss H) = A₀.waste x H :=
    Finset.sum_congr rfl fun i _ => congrFun (A₀.spec (x i)).loss H
  have h₂ : (∑ i, (N i).loss H) = A₀.waste (fun i => (x i).extend P) H :=
    Finset.sum_congr rfl fun i _ => congrFun (A₀.spec ((x i).extend P)).loss H
  rw [h₁,h₂] at hc
  rw [amount,amount,B.capacity_add,B.add_family]
  refine hc.trans ?_
  rw [add_right_comm _ (budget _ _ _ _),add_right_comm _ (budget _ _ _ _),
    add_assoc _ (budget _ _ _ _)]
  exact add_le_add le_rfl hfee

#print axioms record
end Method
end ErdosWoods.Comparison.Orders.Tree
