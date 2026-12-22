import OrdersSweepBasis
import OrdersCoordinateRead

/-! # Adding a full prefix and a matrix of literal taps as legal requests -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Real Sweep
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Fintype X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u H N : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
variable {α R μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν] [Fintype R]
variable {C : α → Circuit K b A q} {M : Matrix R α (𝓞 K)}
    {m D : ℕ} {d : R → ℝ}
namespace Output

def readRow (M : Matrix R α (𝓞 K)) (r : R) (k : b) :
    ((α × b) → 𝓞 K) →ₗ[𝓞 K] 𝓞 K where
  toFun x := ∑ a, M r a * x (a,k)
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.mul_sum,mul_left_comm t]

def panel (b : Type) (M : Matrix R α (𝓞 K)) (m : ℕ) (t : ℝ) (d : R → ℝ) :
    (α × b) ⊕ (R × b) → Request K (α × b) :=
  Sum.elim (fun z => ⟨LinearMap.proj z,t,m⟩)
    (fun z => ⟨readRow M z.1 z.2,d z.1,0⟩)

omit [NumberField K] [Fintype R] [Fintype b] in
theorem panel_legal (hm : ∃ i, m ∣ D^i) (hd : ∀ i, d i ≤ t) :
    Method.names (panel b M m t d) D t := by
  constructor
  · rintro (z|z)
    · exact le_rfl
    exact hd z.1
  · rintro (z|z)
    · exact Or.inr hm
    exact Or.inl rfl

omit [NumberField K] [Fintype b] in
theorem panel_one [DecidableEq α] (d : α → ℝ) :
    panel b (1 : Matrix α α (𝓞 K)) m t d = Implementation.sample α b K m t d := by
  funext z
  rcases z with z|⟨a,k⟩
  · rfl
  · have he : readRow (1 : Matrix α α (𝓞 K)) a k = LinearMap.proj (a,k) := by
      ext x
      simp [readRow,Matrix.one_apply,ite_mul]
    exact congrArg (fun f => Request.mk f (d a) 0) he

def waves (C : α → Circuit K b A q) (k : b) (x : X) (a : α) := (C a).out k x

omit [NumberField K] [Fintype X] [Nonempty X] in
theorem panel_eq :
    requests C (panel b M m t d) =
      (∑ a, (C a).frontTap m t) +
      Bands.matrixBill M (waves C) (fun k a => (C a).typed k) d := by
  rw [requests,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rfl

#print axioms panel_eq
#print axioms panel_one
end Output
end ErdosWoods.Comparison.Orders.Tree
