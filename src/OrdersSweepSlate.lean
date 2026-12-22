import OrdersSweepRequests

/-! # Common readings in the zero-scale row cost -/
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

def slate :=
  marks (raw C (index_map G)) B t +
    (∑ i, (combined C (index_map G) i).frontTap m u) +
    base C (index_map G) H

theorem slate_pure : (slate C B m u t H).Pure := by
  rw [slate,Test.Pure,Test.all_add,Test.all_add]
  refine ⟨⟨marks_pure _ _ _,Test.Taps.pure ?_⟩,(base_taps _ _ _).pure⟩
  simp [Circuit.frontTap,Test.Taps]

theorem slate_front [NeZero m] (L : ScaledModel v κ) (k : b) (i : α) :
    Read.tap (up u) (fun _ w => modO m (Output.waves (combined C (index_map G)) k w i))
      ≤ (slate C B m u t H).read L := by
  rw [slate,Test.read_add,Test.read_add,Test.read_sum]
  refine le_sup_of_le_left (le_sup_of_le_right (le_trans ?_
    (Finset.le_sup (s:=Finset.univ)
    (f:=fun j => ((combined C (index_map G) j).frontTap m u).read L) (Finset.mem_univ i))))
  rw [Circuit.prefix_read]
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  exact World.at_pi.mp (World.sees_tap.mp hz).2 k

theorem slate_assay (M : Matrix R α (𝓞 K)) (d : R → ℝ) :
    assay C (index_map G) B (Output.panel b M m u d) t H =
      slate C B m u t H + Sweep.Bands.matrixBill M (Output.waves (combined C (index_map G)))
        (fun k j => (combined C (index_map G) j).typed k) d := by
  rw [assay,Output.panel_eq,slate]
  ac_rfl

theorem slate_value (M : Matrix R α (𝓞 K)) (d : R → ℝ) :
    value C B (Output.panel b M m u d) P t H a =
      P.C.cost (slate C B m u t H + Sweep.Bands.matrixBill M
        (Output.waves (combined C (index_map G)))
        (fun k j => (combined C (index_map G) j).typed k) d) -
        P.C.cost (base C (index_map G) H) - a := by
  rw [value,charge,net,slate_assay]

#print axioms slate_front
#print axioms slate_value
end Implementation
end ErdosWoods.Comparison.Orders.Tree
