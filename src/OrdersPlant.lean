import OrdersLevelCells
import OrdersShadowFamily

/-!
# Adding the digit alphabet to a raw packet

Each letter is extended by a product of independent residue fields.
Every input feeding a leaf remains local to that leaf.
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

variable (P : Operation K D s χ)

abbrev Letters (b : Type) := (j : s.Leaf) → b → (P.reg j).Digit

def env (b : Type) [Fintype b] (q : Direction η s I) : Env (P.Letters b) :=
  Env.pi fun j => Env.atom (q.sector j) (b → (P.reg j).Digit)

def extend (x : Raw K b A q) : Raw K b (A.prod (P.env b q)) q where
  val j i z := (P.reg j).store (x.val j i z.1) (z.2 j i)
  typed j i := by
    intro z w h
    exact congrArg₂ (P.reg j).store (x.typed j i h.1) (congrFun (h.2 j le_rfl) i)

def enabled (x : Raw K b A q) := ∀ j i z, (P.reg j).usable (x.val j i z)

def r (j : s.Leaf) := (P.factor j : 𝓞 K)

omit [Finite X] [Nonempty X] in
theorem enabled_at {x : Raw K b A q} (hx : P.enabled x) {j : s.Leaf} {i : b}
    (z w : X × P.Letters b)
    (h : ∀ τ ∈ (P.reg j).labels, Width.Res.red P.place (τ⁻¹ • (P.extend x).val j i z) =
      Width.Res.red P.place (τ⁻¹ • (P.extend x).val j i w)) :
    (P.extend x).val j i z - P.r j * x.val j i z.1 =
      (P.extend x).val j i w - P.r j * x.val j i w.1 :=
  (P.reg j).reveal (hx j _ _) (hx j _ _) h

omit [Finite X] [Nonempty X] in
theorem extends_injective (x : Raw K b A q) (z w : X × P.Letters b)
    (h : ∀ j i, (P.extend x).val j i z - P.r j * x.val j i z.1 =
      (P.extend x).val j i w - P.r j * x.val j i w.1) : z.2 = w.2 :=
  funext fun j => funext fun i => (P.reg j).read (h j i)

open Filter
variable {ι : Type} {f : Ultrafilter ι}
  (L : Series f)

def price (b : Type) [Fintype b] (I : Sector) (t : ℝ) :=
  Fintype.card b * (I.mass * t * (∑ j, P.length j))

theorem total_cost (q : Direction η s I) (b : Type) [Fintype b] (ht : 0 ≤ t) :
    (Shadow.total L (P.env b q) t).cost = Asymptotic.const f (P.price b I t) := by
  rw [env,Shadow.digits_total L _ ht]
  congr 1
  rw [price,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.cast_pow,log_pow,q.same_mass,Operation.length,Register.length]
  ring

theorem total_price (q : Direction η s I) (b α : Type) [Fintype b] [Fintype α] (ht : 0 ≤ t) :
    (Shadow.total L (Env.pi fun _ : α => P.env b q) t).cost =
      Asymptotic.const f (Fintype.card α * P.price b I t) := by
  rw [Shadow.total_pi]
  simp only [P.total_cost L q b ht,Finset.sum_const,Finset.card_univ]
  rw [←nsmul_eq_mul, map_nsmul]

#print axioms total_price
end Operation
end ErdosWoods.Comparison.Orders.Tree
