import SpectralInterleaved
import SelectedArchiveCoupled

/-! # Interpreting the collective readings on independent copies -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
open Filtration (Column)
open ErdosWoods.Comparison.Orders.Metric
variable {K : Type} [Field K] [NumberField K] {I : Sector}
  {α m : Type} [Fintype α] [Fintype m]
  {β γ : Type} [Fintype β] [Fintype γ] {N : β → ℕ}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series}
  (M : Machine K A (α × m) γ N)
  (F : ∀ j, Discount.Flag K (Symmetric.Rows (N j)))
  (B : Matrix (Column N) (Column N) (𝓞 K))

def revenue := basal M + priorTest M

def bridge := differences M + M.Y.localTest (fun j => F j.2)

def increments (t : β → ℝ) (j : Column N) : ℝ := t j.1 + (F j.1).weight j.2

def dataAt (x : W.Val (fun _ => X)) (a : α × m) : W.Val (fun _ => Jet.Inputs K γ (Column N)) :=
  fun i ω => M.signal a (x i ω)

theorem sees_revenue {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((revenue M).read L) x ↔
      (∀ i, Jet.accepts W M.cut (M.d i) 0 (dataAt M x i)) ∧
      W.Sees ((M.fixed + M.old).read L) x ∧
      ∀ i, Jet.accepts W M.cut M.prefixDepth M.modulus (dataAt M x i) := by
  simp only [revenue,basal,priorTest,prefixExtra,Test.read_add,World.sees_sup,Test.read_sum,
    World.sees_finset_sup,ha,true_and,mem_univ,forall_true_left,Jet.seen_extra _ ha]
  rfl

theorem sees_bridge (hB : ActsByBlocks B F)
    {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((bridge M F).read L) x ↔
    ∀ i, Jet.basisTaps W M.cut (M.d i) M.U B (increments F M.t) (dataAt M x i) := by
  simp only [bridge,differences,Family.localTest,Test.read_add,World.sees_sup,Test.read_sum,
    World.sees_finset_sup,mem_univ,forall_true_left,Test.read_tap,Tap.sees_read,
    ha,true_and,Jet.basisTaps,increments]
  rw [forall_and]
  refine and_congr Iff.rfl ?_
  conv_lhs => rw [Prod.forall]
  refine forall_congr' fun a => ?_
  rw [Sigma.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Machine.Y,Family.basisArg,dataAt,add_assoc]
  apply Iff.of_eq
  congr 1
  funext k ω
  exact (hB (M.signal a (x k ω)).2 i j).symm

#print axioms sees_bridge
end ErdosWoods.Comparison.Orders.Tree.Polar
