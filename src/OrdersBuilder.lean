import OrdersPacketRun

/-!
# Uniform choice of circuits throughout a run

Each packet, even with a new alphabet, is compiled by one method.
The input lengths are the smallest nonnegative simultaneous log bounds
on the coordinates. This gives both the error in each comparison and a
deterministic bound on the output size, without using the ambient model.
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


structure Method (β : Module.Basis r ℤ (𝓞 K)) (b : Type) [Fintype b] (s : Shape) where
  matrix : s.Leaf → b → b → 𝓞 K
  table : b → b → b → 𝓞 K
  h : ℝ
  ℓ : ℝ
  growth : Circuit.Growth β table h
  pad : 0 ≤ ℓ

namespace Method
variable (A₀ : Method β b s) (x : Source K b q)

def readings (j : s.Leaf) : Set ℝ :=
  insert 0 (Set.range fun u : x.X × b × r =>
    log |(β.equivFun (x.signal.inputs A₀.matrix j u.2.1 u.1) u.2.2 : ℝ)|)

theorem finite (j : s.Leaf) : (A₀.readings x j).Finite :=
  (Set.finite_range _).insert _

def width (j : s.Leaf) : ℝ := sSup (A₀.readings x j)

theorem width_nonneg (j : s.Leaf) : 0 ≤ A₀.width x j :=
  le_csSup (A₀.finite x j).bddAbove (Set.mem_insert _ _)

theorem short (j : s.Leaf) (z : x.X) :
    Circuit.Short β (fun i => x.signal.inputs A₀.matrix j i z) (A₀.width x j) := by
  intro i k
  dsimp only
  by_cases hz : |(β.equivFun (x.signal.inputs A₀.matrix j i z) k : ℝ)| = 0
  · rw [hz]
    exact (exp_pos _).le
  apply (log_le_iff_le_exp (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))).mp
  exact le_csSup (A₀.finite x j).bddAbove (Set.mem_insert_of_mem _ ⟨(z,i,k),rfl⟩)

theorem width_le {j : s.Leaf} {a : ℝ} (ha : 0 ≤ a)
    (hx : ∀ z, Circuit.Short β (fun i => x.signal.inputs A₀.matrix j i z) a) :
    A₀.width x j ≤ a := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro y hy
  rcases hy with rfl | ⟨⟨z,i,k⟩,rfl⟩
  · exact ha
  dsimp only
  by_cases hz : |(β.equivFun (x.signal.inputs A₀.matrix j i z) k : ℝ)| = 0
  · rwa [hz,log_zero]
  exact (log_le_iff_le_exp (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))).mpr (hx z i k)

def length := Circuit.runLength s (A₀.width x) A₀.h A₀.ℓ

def loss (H : ℝ) := Circuit.gates s * Circuit.tariff b r H (A₀.length x) A₀.ℓ

structure Fits (C : Implementation x.signal) : Prop where
  matrix : C.matrix = A₀.matrix
  table : C.table = A₀.table
  loss : C.loss = A₀.loss x
  prep : Circuit.Prepared C.C (x.signal.inputs A₀.matrix) β A₀.table
    (A₀.length x) A₀.ℓ (A₀.length x)

theorem fits : ∃ C, A₀.Fits x C := by
  obtain ⟨Y,_,_,B,C,hC⟩ := Circuit.prepare q (x.signal.inputs A₀.matrix) (A₀.width x)
    (x.signal.typed_inputs) (A₀.width_nonneg x) (A₀.short x) A₀.growth A₀.pad le_rfl
  exact ⟨implement hC,rfl,rfl,rfl,hC⟩

def plan : Implementation x.signal := (A₀.fits x).choose

theorem spec : A₀.Fits x (A₀.plan x) := (A₀.fits x).choose_spec

#print axioms spec
end Method
end ErdosWoods.Comparison.Orders.Tree
