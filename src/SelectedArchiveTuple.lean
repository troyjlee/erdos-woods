import SelectedArchiveGate
/-! # Uniform arithmetic windows of the selected graph and reserve -/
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
  {xa : α → m → (γ ⊕ Column N) → X → 𝓞 K}
  (hx : ∀ a k i, A.Typed I (xa a k i))
  (σ : Gal(K/ℚ)) (Y : γ → Column N → 𝓞 K)
variable {κ : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
    {W : World L.series} {c : Cut} {ℓ : ℕ} {w : ℝ}
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.WindowPrice
variable (d : α → ℝ) (t : β → ℝ) (u : ℝ) (ℓ₀ : ℕ) (w₀ : ℝ)
    {base old : Test K A} (hbase : base.Taps) (hold : old.Pure)
    (M : Machine K A (α × m) γ N)

def tuple (ℓ : ℕ) (w : ℝ) : Test K A :=
  ∑ i, Jet.extra (c:=M.cut) (M.typed i) ℓ w

omit [NumberField K] [Fintype X] [Nonempty X] in
lemma scale_tuple (a : ℝ) : (tuple M ℓ w).scale a = tuple M ℓ (a * w) := by
  simp only [tuple,Jet.extra,Test.tap,map_sum,map_add,Test.scale_run]

theorem sees_tuple {x : W.Val (fun _ => X)} (ha : W.Assigns (fun _ => A) x) :
    W.Sees ((tuple (machine hx σ Y d t u ℓ₀ w₀ hbase hold) ℓ w).read L) x ↔
      ∀ a k j, W.HasTapMod (.full I) w ℓ (fun i ω => xa a k j (x i ω)) := by
  simp only [tuple, Test.read_sum, World.sees_finset_sup, mem_univ, forall_true_left,ha,true_and]
  rw [Prod.forall]
  refine forall_congr' fun a => forall_congr' fun k => ?_
  rw [Jet.seen_extra _ ha]
  exact gate_iff σ Y (fun i ω j => xa a k j (x i ω))

#print axioms sees_tuple
end ErdosWoods.Comparison.Orders.Tree.Polar
