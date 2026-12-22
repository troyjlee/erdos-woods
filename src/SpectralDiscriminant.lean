import SpectralFiniteHeight
import SelectedNullFixed
import OrdersShaping

/-!
# Match the finite different with the absolute discriminant term in the shaping radius
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Filtration
open scoped Classical BigOperators Topology
variable {E : Type} [Field E] [NumberField E] {s : Size} {F : Layout s}
  {S : Finset ℕ}

theorem scalar_integer (E : Type) [Field E] [NumberField E] (n : ℤ) :
    archScalar (n:E) = log |(n:ℝ)| := by
  simp only [archScalar,← InfinitePlace.norm_embedding_eq,map_intCast,
    Complex.norm_intCast,←sum_mul,Place.sum_weight_inf,one_mul]

theorem discriminant_eq (hd : (discr E).natAbs.primeFactors ⊆ S) :
    localDifferent E S = OAI.NumberTheory.ABC.logRootDiscriminant E := by
  have h : Function.support (fun v : FinPlace E =>
      v.place.weight * log (v.abv (discr E))) ⊆ (points E S : Set _) := by
    intro v hv
    apply mem_points.mpr
    apply hd
    refine Nat.mem_primeFactors.mpr ⟨v.resPrime.prop,?_,Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩
    by_contra hn
    apply hv
    dsimp only
    rw [← Jets.discr_norm,discr_unit hn,log_one,mul_zero]
  rw [OAI.NumberTheory.ABC.logRootDiscriminant,←scalar_integer E,archScalar_eq,
    finsum_eq_sum_of_support_subset _ h,localDifferent]
  simp only [Descent.different,Jets.discr_norm,mul_div_assoc',mul_neg,
    sum_neg_distrib,←sum_div]

theorem eventually_different (E : Type) [Field E] [NumberField E] :
    ∀ᶠ S : Finset ℕ in Filter.atTop,
      localDifferent E (S.filter Nat.Prime) = OAI.NumberTheory.ABC.logRootDiscriminant E := by
  filter_upwards [Filter.eventually_ge_atTop (discr E).natAbs.primeFactors] with S hS
  exact discriminant_eq (fun _ hp => mem_filter.mpr ⟨hS hp,(Nat.mem_primeFactors.mp hp).1⟩)

#print axioms eventually_different

end ErdosWoods.Comparison.Orders.Radicals
