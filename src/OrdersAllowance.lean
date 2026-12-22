import OAI.NumberTheory.Beal.WindowPrice.System

/-!
# Product formula allowances with an arbitrary additional test

The first list is kept fixed during the block argument. Substitution
adds auxiliary tests, for which ordinary separate window fees suffice.
The allowance already includes the scale factor on the first list.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice
variable {K : Type} [Field K] [NumberField K]
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {κ c : ℝ} {T : Test K A} {P : WindowPrice.System K}

/-- Dilation-aware allowance for the windows in `T`, including the scale. -/
def Allowance (P : WindowPrice.System K) (κ : ℝ) (T : Test K A) (c : ℝ) : Prop :=
  ∀ (E : Test K A) {S : Finset (FinPlace K)}, (T + E).Covered S →
    ∑ v ∈ S, v.place.weight * (P.C.cost (T + E) - (P.W v κ).cost (T + E)) ≤
      P.C.cost ((T + E).discount κ) - P.C.cost (T + E) + c + κ * E.fee

theorem Allowance.separate (P : WindowPrice.System K) (hk : 0 < κ) (T : Test K A) :
    Allowance P κ T (κ * T.fee) := by
  intro E S h
  simpa only [map_add Test.fee,mul_add,add_assoc] using P.pf hk h

theorem Allowance.mono (h : Allowance P κ T c) {c' : ℝ} (hc : c ≤ c') :
    Allowance P κ T c' :=
  fun E _ ht => (h E ht).trans (add_le_add (add_le_add le_rfl hc) le_rfl)

theorem Allowance.add (h : Allowance P κ T c) (E : Test K A) :
    Allowance P κ (T + E) (c + κ * E.fee) := by
  intro B S hh
  rw [add_assoc T] at hh
  simpa only [map_add Test.fee,mul_add,add_assoc] using h (E + B) hh

theorem Allowance.pure (h : Allowance P κ T c) (S : Finset (FinPlace K)) (ht : T.Pure) :
    ∑ v ∈ S, v.place.weight * (P.C.cost T - (P.W v κ).cost T) ≤ c := by
  have hu : (T + 0).Covered S := by simpa using ht.covered S
  simpa only [add_zero,ht.discount,sub_self,zero_add,map_zero,mul_zero] using h 0 hu

#print axioms Allowance.separate
end ErdosWoods.Comparison.Orders
