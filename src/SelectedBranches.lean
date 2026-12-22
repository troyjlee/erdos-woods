import SelectedDiscriminant
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The two branches over a fixed embedding

Column one is the restriction of the chosen embedding, while column five
is characterized by the negative value of the cyclotomic trace.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField
open scoped Classical

variable {t : ℚ} {E L : Type*} [Field E] [NumberField E] [Field L] [CharZero L]
  (r : Radicals t E)

theorem alpha_coe : ((r.alpha : r.coeff) : E) = r.trace := rfl

theorem alpha_sq_coeff : (r.alpha : r.coeff) ^ 2 = 3 := by
  apply Subtype.ext
  exact r.trace_sq

theorem coeff_ext {σ τ : r.coeff →+* L} (he : σ r.alpha = τ r.alpha) : σ = τ := by
  have h : σ.toRatAlgHom = τ.toRatAlgHom := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact he
  exact congrArg AlgHom.toRingHom h

theorem coeff_opposite {σ τ : r.coeff →+* L} (hne : σ ≠ τ) :
    σ r.alpha = -τ r.alpha := by
  apply Or.resolve_left _ (mt (r.coeff_ext (σ:=σ) (τ:=τ)) hne)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow σ,← map_pow τ,r.alpha_sq_coeff,map_ofNat,map_ofNat]

variable (ι : E →+* L)

omit [CharZero L] in
theorem coeff_sign (σ : r.coeff →+* L) :
    σ r.alpha = ι r.trace ∨ σ r.alpha = -ι r.trace := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow σ,← map_pow ι,r.alpha_sq_coeff,r.trace_sq,map_ofNat,map_ofNat]

def branchIndex (σ : r.coeff →+* L) : Bool := decide (σ r.alpha ≠ ι r.trace)

variable [IsAlgClosed L]

theorem branchIndex_bijective : Function.Bijective (r.branchIndex ι) := by
  rw [Fintype.bijective_iff_injective_and_card,Fintype.card_bool,
    NumberField.Embeddings.card,r.rank]
  refine ⟨?_,rfl⟩
  intro σ τ h
  apply r.coeff_ext
  simp only [branchIndex,decide_eq_decide] at h
  by_cases e : σ r.alpha = ι r.trace
  · exact e.trans (not_not.mp (mt h.mpr (not_not.mpr e))).symm
  exact ((r.coeff_sign ι σ).resolve_left e).trans ((r.coeff_sign ι τ).resolve_left (h.mp e)).symm

/-- The two columns enumerate all coefficient embeddings without duplication. -/
def branch : Bool ≃ (r.coeff →+* L) :=
  (Equiv.ofBijective (r.branchIndex ι) (r.branchIndex_bijective ι)).symm

theorem branch_one : r.branch ι false r.alpha = ι r.trace := by
  have h : r.branchIndex ι (r.branch ι false) = false := (r.branch ι).symm_apply_apply _
  simpa [branchIndex] using h

theorem branch_five : r.branch ι true r.alpha = -ι r.trace := by
  have h : r.branchIndex ι (r.branch ι true) = true := (r.branch ι).symm_apply_apply _
  exact (r.coeff_sign ι _).resolve_left (by simpa [branchIndex] using h)

theorem branch_apply (b : Bool) :
    r.branch ι b r.alpha = ι (r.z ^ power b + (r.z ^ power b)⁻¹) := by
  cases b
  · simpa [power,trace] using r.branch_one ι
  simp only [power,ite_true,r.five_trace,map_neg,r.branch_five]

theorem branch_col (g : Gal(E/ℚ)) :
    r.branch ι (r.col g) = ι.comp (g.toRingEquiv.toRingHom.comp r.coeff.val.toRingHom) := by
  apply r.coeff_ext
  change _ = ι (g r.trace)
  cases h : r.col g
  · rw [r.branch_one,(r.col_false g).mp h]
  rw [r.branch_five,(r.col_true g).mp h,map_neg]

theorem branch_false : r.branch ι false = ι.comp r.coeff.val.toRingHom := by
  apply r.coeff_ext
  exact r.branch_one ι

#print axioms branch_apply
#print axioms branch_col
end ErdosWoods.Comparison.Orders.Radicals
