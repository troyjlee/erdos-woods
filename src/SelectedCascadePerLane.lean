import SelectedCascadeCounted
/-! Geometric normalization of a single path of repeated windows. -/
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


section
variable {D : Type} [Fintype D] [DecidableEq D] (P : Mux K A Unit D 1)

def length (b : Band) (n : ℕ) := ∑ j : Fin (n+1), ratio b ^ j.val

theorem length_pos (b : Band) (n : ℕ) : 0 < length b n :=
  sum_pos (fun _ _ => pow_pos (ratio_pos _) _) univ_nonempty

omit [NumberField K] in
theorem per_lane (d : D) (c : ℝ) :
    (∑ f : Fiber n d, (P.grid g n).weight ⟨d,f⟩ * c) =
      (∑ s : WindowProtocol D n, (P.factor g s).val) *
        (P.weight d * c / length (P.base d) n) := by
  rw [← (line d).sum_comp (fun s : WindowProtocol D n => (P.factor g s).val),
    Fintype.sum_prod_type_right,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_congr rfl (fun j _ => Average.sheet_weight P g d f j), ←mul_sum]
  rw [mul_assoc]
  rw [show ∑ j : Fin (n+1), ratio (P.base d)^j.val = length (P.base d) n from rfl,
    mul_div_cancel₀ _ (length_pos _ _).ne']
  simp [grid,stretch,Mux.weight,div_eq_mul_inv]
  ring

end

variable [Finite X]

theorem restCost :
    (∑ d ∈ (active B E n)ᶜ, basic (gridAt B Q hk g n) d) =
      total B Q hk g n * Q.gridFee n := by
  rw [←sum_coe_sort,← includeRest.sum_comp, Fintype.sum_sigma,gridFee,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  refine Eq.trans ?_ (per_lane g n (mount B Q hk) (.inr d)
    (psi (ratio (Q.base d)) + (Q.win d).rms))
  refine sum_congr rfl fun f _ => ?_
  change basic (gridAt B Q hk g n) ⟨.inr d,f⟩ = _
  simp [basic,gridAt,grid,stretch,mount,solo]

#print axioms restCost
end Pack
end ErdosWoods.Comparison.Orders.Cascade
