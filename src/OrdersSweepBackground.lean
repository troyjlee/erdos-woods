import OrdersSweepEntry

/-! # Retaining a shorter copy of the background at no cost -/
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


namespace Circuit
theorem background_mono (C : Circuit K b A q) (h : t ≤ H) :
    ((C.background t).read L) ≤ (C.background H).read L := by
  induction C with
  | leaf => exact le_rfl
  | fork x y z tz m hx hy =>
    simp only [background,Test.read_add,Test.read_sum]
    refine sup_le_sup (sup_le_sup (sup_le_sup hx hy) le_rfl)
      (Finset.sup_mono_fun fun i _ => ?_)
    refine Read.le_iff.mpr fun W w hw => ?_
    rw [Test.read_tap,Tap.sees_read] at hw ⊢
    exact ⟨hw.1,hw.2.mono h⟩
end Circuit

namespace Implementation
open Shadow
variable {U : α → Type} [∀ i, Finite (U i)] [∀ i, Nonempty (U i)]
    {G : ∀ i, Env (U i)} {x : ∀ i, Raw K b (G i) q}
    (C : ∀ i, Implementation (x i))
    (B : μ → Mark K α s) (P : System K)
    (m : ℕ) (u t H a : ℝ)

theorem base_mono (h : t ≤ H) :
    (base C (index_map G) t).read L ≤ (base C (index_map G) H).read L := by
  simp only [base,Test.read_sum]
  exact Finset.sup_mono_fun fun _ _ => Circuit.background_mono _ h

theorem slate_augmented [Profiles] (h : t ≤ H)
    (F : Test K ((Env.pi G).prod (shadow C))) :
    P.C.cost (slate C B m u t H + base C (index_map G) t + F) =
      P.C.cost (slate C B m u t H + F) := by
  apply le_antisymm <;> transfer_price P.C_transfer <;> intro L <;>
    rw [←Asymptotic.const_le (u:=L.U),L.const_testPrice,L.const_testPrice] <;>
    simp only [slate,Test.read_add] <;>
    rw [sup_eq_left.mpr (le_sup_of_le_right (base_mono (L:=L) C t H h))]

theorem extended_value [Profiles] (h : t ≤ H) (M : Matrix R α (𝓞 K)) (d : R → ℝ) :
    value C B (Output.panel b M m u d) P t H a =
      P.C.cost (slate C B m u t H + base C (index_map G) t + Sweep.Bands.matrixBill M
        (Output.waves (combined C (index_map G)))
        (fun k j => (combined C (index_map G) j).typed k) d) -
        P.C.cost (base C (index_map G) H) - a := by
  rw [slate_value,slate_augmented _ _ _ _ _ _ _ h]

#print axioms extended_value
end Implementation
end ErdosWoods.Comparison.Orders.Tree
