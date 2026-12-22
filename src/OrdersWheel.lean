import OrdersSchedules
import OrdersStability

/-!
# Frobenius labels in the two trace columns

Modulo 12, the two signs of a trace column have the same action on the
real subfield. Each column thus receives two of the four reduced classes,
independently of the degree of the full radical extension.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
open Jets
variable {t₀ : ℚ} (r₀ : Radicals t₀ K) (σ : Gal(K/ℚ))

def residue (a b c : Bool) : ℕ :=
  let k := if a = b then 1 else 5
  if c then 12 - k else k

theorem residue_eq (a b c d e : Bool) :
    residue a b c = residue a d e ↔ b = d ∧ c = e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem trace_residue {a b c : Bool} (ha : r₀.col σ = a) (τ : Gal(K/ℚ))
    (h : τ r₀.z = r₀.z ^ residue a b c) :
    r₀.col (σ⁻¹ * τ) = b := by
  have he : r₀.z ^ residue a b c + (r₀.z ^ residue a b c)⁻¹ =
      if a = b then r₀.trace else -r₀.trace := by
    have hi : ∀ j : ℕ, j ≤ 12 → r₀.z ^ (12-j) = (r₀.z ^ j)⁻¹ := by
      intro j hj
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel hj]
      exact r₀.prim.pow_eq_one
    rcases eq_or_ne a b with he|he <;> cases c
    · simp [residue,he,Radicals.trace]
    · simp only [residue,he,ite_true,hi 1 (by decide),inv_inv,pow_one,Radicals.trace]
      exact add_comm _ _
    · simpa [residue,he] using r₀.five_trace
    · simpa [residue,he,hi 5 (by decide),add_comm] using r₀.five_trace
  have hs : τ r₀.trace = if a = b then r₀.trace else -r₀.trace := by
    simpa only [Radicals.trace,map_add,map_inv₀,h] using he
  cases a <;> cases b <;> simp only [r₀.col_true,r₀.col_false] at ha ⊢ <;>
    rw [AlgEquiv.mul_apply, ← σ.injective.eq_iff, ← AlgEquiv.mul_apply, mul_inv_cancel,
        AlgEquiv.one_apply, hs] <;> simp [ha]

variable [IsGalois ℚ K]

theorem frob_power :
    ∀ᶠ v : FinPlace K in cofinite, frob v r₀.z = r₀.z ^ (v.resPrime.val % 12) := by
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ : Gal(K/ℚ), ∀ j : Fin 12,
      τ r₀.z ≠ r₀.z ^ j.val → v.abv (τ r₀.z - r₀.z ^ j.val) = 1 := by
    refine eventually_all.mpr fun τ => eventually_all.mpr fun j => ?_
    by_cases h : τ r₀.z = r₀.z ^ j.val
    · exact Eventually.of_forall fun _ h' => False.elim (h' h)
    exact (Place.eventually_iff_fin.mp (Place.eventually_one (sub_ne_zero.mpr h))).mono
      fun _ he _ => he
  filter_upwards [hu] with v h
  by_contra hn
  have hh : v.abv (frob v r₀.z - r₀.z ^ (v.resPrime.val % 12)) = 1 :=
    h (frob v) ⟨_,Nat.mod_lt _ (by decide : 0 < 12)⟩ hn
  rw [r₀.prim.eq_orderOf,pow_mod_orderOf] at hh
  exact (frob_spec v ⟨r₀.z,r₀.prim.isIntegral (by decide)⟩).ne hh

theorem frob_class :
    ∀ᶠ v : FinPlace K in cofinite, ∀ b c : Bool,
      v.resPrime.val % 12 = residue (r₀.col σ) b c → r₀.col (σ⁻¹ * frob v) = b := by
  filter_upwards [frob_power r₀] with v h
  intro b c hc
  exact trace_residue r₀ σ rfl (frob v) (h.trans (congrArg (r₀.z ^ ·) hc))

#print axioms frob_class
end ErdosWoods.Comparison.Orders.Discount
