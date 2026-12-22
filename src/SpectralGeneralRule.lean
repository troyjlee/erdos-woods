import SpectralBlockFirst
import SpectralFunded
import OrdersMarkers

/-!
# The simultaneous product formula in arbitrary test contexts
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {X Y : Type} [Finite X] [Nonempty X]
  [Finite Y] [Nonempty Y] {A : Env X} (E : Env Y)
  {κ : ℝ} (hk : 0 < κ)

omit [Nonempty X] in
theorem Funded.first {T : Test K A} {c : ℝ} (h : Funded hk T c) :
    Funded hk (T.pull (Env.local_fst (B:=E))) c := by
  obtain ⟨J,i,B,rfl,hb⟩ := h
  refine ⟨J,i,fun j => (B j).first E,?_,?_⟩
  · simp only [Block.test_first,map_sum]
  · simpa only [Block.fee_first] using hb

variable {P : WindowPrice.System K}

theorem LiteralRule.extend (h : LiteralRule P) : Rule P := by
  have := Cone.costs
  have := bose
  have := profiles
  intro X _ _ A J _ B κ hk U V hv
  have H : Funded hk (∑ j, (B j).test hk) (∑ j, (B j).fee) :=
    ⟨J,inferInstance,B,rfl,le_rfl⟩
  rw [add_assoc]
  refine Context.extend P hk (fun {_} [_] [_] {_} T c => Funded hk T c)
    ?_ ?_ H U hv
  · intro X _ _ A T c ht Y _ _ E
    exact ht.first E hk
  · intro X _ _ A T c ht U hu V hv
    obtain ⟨J,i,B,rfl,hb⟩ := ht
    rw [←add_assoc]
    exact (h B hk U hu hv).trans (add_le_add (add_le_add le_rfl hb) le_rfl)

#print axioms LiteralRule.extend
end ErdosWoods.Comparison.Orders.Cascade
