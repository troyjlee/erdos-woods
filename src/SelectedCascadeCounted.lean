import SelectedCascadeOnPage
/-! Mean costs of the main sites in a packed dilation grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open Sensor Mux Jacobi Jacobi.Trail Carriers Ledger Profile
namespace Pack

variable {K X E J : Type} [Field K] [NumberField K]
  {A : Env X} (B : J → Block K A) (Q : Mux K A Unit E 1) {κ : ℝ} (hk : 0 < κ)

variable [Fintype E] [Fintype J] (g : Factor) (n : ℕ)


variable [Finite X] [Nonempty X]

def complete (σ : K →+* ℂ) :=
  (atlas B Q hk g n).gate (program B Q hk g σ) (ages B Q hk g n)

def total := ∑ s : Page B E n, ((mount B Q hk).factor g s).val

omit [Finite X] [Nonempty X] in
theorem total_pos : 0 < total B Q hk g n :=
  sum_pos (fun s _ => ((mount B Q hk).factor g s).property) univ_nonempty

theorem principal_eq (σ : K →+* ℂ) :
    principal σ (complete B Q hk g n σ) =
      (∑ i : J × Page B E n,
        tariff B Q hk g i * ((B i.1).gauge σ).node ((B i.1).arch σ)) +
        ∑ d : active B E n, Atlas.tail (gridAt B Q hk g n) d := by
  rw [complete, Atlas.price_eq]
  exact congrArg (· + _) (sum_congr rfl (fun i _ => paid_eq B Q hk g i σ))

theorem meanInvoice :
    κ * invoice (complete B Q hk g n) =
      total B Q hk g n * (∑ j, (B j).fee) + κ *
        ((∑ d : active B E n, Atlas.tail (gridAt B Q hk g n) d) +
        ∑ d ∈ (active B E n)ᶜ, basic (gridAt B Q hk g n) d) := by
  simp only [invoice,principal_eq,expect_add_distrib,Fintype.expect_const,expect_sum_comm,
    ←mul_expect]
  rw [add_assoc,mul_add]
  congr 1
  swap
  · congr!
  rw [Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [total,sum_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  dsimp only [tariff,factorAt,Block.fee]
  field_simp

#print axioms meanInvoice
end Pack
end ErdosWoods.Comparison.Orders.Cascade
