import SpectralPresentation

/-!
# The contribution of the finite places after a change of field
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Selected
open NumberField Finset Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]

def finiteOnly (x : Fin 2 → K) : Place K → ℝ
  | .inf _ => 0
  | .fin v => finiteLog v x

theorem onlySupport (x : Fin 2 → K) : Function.HasFiniteSupport (finiteOnly x) := by
  apply ((finiteSupport x).image Place.fin).subset
  intro w hw
  cases w with
  | inf v => exact (hw rfl).elim
  | fin v => exact ⟨v,hw,rfl⟩

theorem onlySum (x : Fin 2 → K) :
    finiteHeight x = ∑ᶠ v : Place K, v.weight * finiteOnly x v := by
  have h : Function.HasFiniteSupport (fun v : Place K => v.weight * finiteOnly x v) :=
    (onlySupport x).mul_right Place.weight
  rw [Place.finsum_split h]
  simp only [finiteOnly,mul_zero,sum_const_zero,zero_add]
  rfl

theorem finiteHeight_map (f : K →+* E) (x : Fin 2 → K) :
    finiteHeight (f ∘ x) = finiteHeight x := by
  rw [onlySum,onlySum,← Place.weighted_comap f (onlySupport x)]
  refine finsum_congr fun w => congrArg (w.weight * ·) ?_
  cases w with
  | fin v =>
    simp only [Place.comap_fin,finiteOnly,finiteLog,sup_two,FinPlace.abv_comap,Function.comp_apply]
  | inf v => rw [Place.comap_inf];rfl

def archScalar (c : E) :=
  ∑ v : InfinitePlace E, (Place.inf v).weight * log (v c)

theorem archScalar_eq (c : E) :
    archScalar c = -∑ᶠ v : FinPlace E, v.place.weight * log (v.abv c) := by
  have pf := Place.product_formula c
  rw [Place.finsum_split (scalar_support c)] at pf
  exact eq_neg_of_add_eq_zero_left pf

theorem archScalar_sq (c : E) : archScalar (c^2) = 2 * archScalar c := by
  simp only [archScalar,map_pow,log_pow,Nat.cast_ofNat,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem arch_scalar {z : E} {x : Fin 2 → E} {c : E}
    (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) (hc : c ≠ 0) :
    archHeight z (fun i => c*x i) = archScalar c + archHeight z x := by
  simp only [archHeight,archLog_scale _ hz hx hc,mul_add,sum_add_distrib,archScalar]

#print axioms finiteHeight_map
#print axioms archScalar_eq
end ErdosWoods.Comparison.Orders.Selected
