import OrdersSweepSlate

/-! # Fixed-depth prices of a reversible linear output -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Discount Real Sweep
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u H N : ℝ} {v : FinPlace K} {L : ScaledModel v κ}
variable {α R μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν] [Fintype R]
variable {M : Matrix R α (𝓞 K)}
    {m D : ℕ} {d : R → ℝ}

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q}
    (C : ∀ i, Implementation (x i))
    (B : μ → Mark K α s) (P : System K)
    (m : ℕ) (u t H a : ℝ)

variable [Profiles]
theorem panel_mono (M : Matrix R α (𝓞 K)) {d e : R → ℝ} (h : d ≤ e) :
    value C B (Output.panel b M m u d) P t H a ≤
    value C B (Output.panel b M m u e) P t H a := by
  let _ := Fintype.ofFinite (((i : α) → U i) × (∀ i, (C i).D))
  rw [slate_value,slate_value]
  exact sub_le_sub (sub_le_sub (Bands.bill_mono P _ h) le_rfl) le_rfl

theorem panel_equal [DecidableEq α] (M : Matrix R α (𝓞 K)) (N : Matrix α R (𝓞 K))
    (hn : N * M = 1) (z : ℝ) :
    value C B (Output.panel b M m u (fun _ => z)) P t H a =
    value C B (sample α b K m u (fun _ => z)) P t H a := by
  let _ := Fintype.ofFinite (((i : α) → U i) × (∀ i, (C i).D))
  rw [←Output.panel_one,slate_value,slate_value]
  exact congrArg (fun r => r - P.C.cost (base C (index_map G) H) - a)
    (Bands.bill_equal P (fun k j => (combined C (index_map G) j).typed k) N hn)

omit [Profiles] in
theorem slate_bg (i : α) :
    (combined C (index_map G) i).background H ≤ slate C B m u t H :=
  (retain_bg C _ H i).trans le_add_self

omit [Profiles] in
theorem slate_marks : marks (raw C (index_map G)) B t ≤ slate C B m u t H :=
  le_trans le_self_add le_self_add

#print axioms panel_mono
#print axioms panel_equal
end Implementation
end ErdosWoods.Comparison.Orders.Tree
