import SelectedCascadeNewton
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Specializing the extra variable at one

The exponent at `none` records the deformation degree. The
remaining exponents must agree with the original coefficient.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Gauss Filter
variable {K A X : Type} [Field K] [NumberField K] [Field A]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}

def atOne (A ν : Type) [Field A] :
    MvPolynomial (Option ν) A →+* MvPolynomial ν A :=
  (Polynomial.evalRingHom 1).comp (MvPolynomial.optionEquivLeft A ν).toRingHom

@[simp] theorem atOne_C (a : A) :
    atOne A ν (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [atOne]

@[simp] theorem atOne_X (j : ν) :
    atOne A ν (MvPolynomial.X (some j)) = MvPolynomial.X j := by
  simp [atOne]

@[simp] theorem atOne_extra : atOne A ν (MvPolynomial.X none) = 1 := by
  simp [atOne]

@[simp] theorem atOne_monomial (m : Option ν →₀ ℕ) (a : A) :
    atOne A ν (MvPolynomial.monomial m a) = MvPolynomial.monomial m.some a := by
  simp [atOne,MvPolynomial.optionEquivLeft_monomial,Polynomial.eval_monomial]

theorem atOne_sum (Q : MvPolynomial (Option ν) A) {U : Finset (Option ν →₀ ℕ)}
    (h : Q.support ⊆ U) (m : ν →₀ ℕ) :
    (atOne A ν Q).coeff m = ∑ e ∈ U with e.some = m, Q.coeff e := by
  conv_lhs => rw [Q.as_sum]
  rw [map_sum,Finset.sum_filter]
  refine (MvPolynomial.coeff_sum Q.support (fun e =>
    (atOne A ν) ((MvPolynomial.monomial e) (Q.coeff e))) m).trans ?_
  apply sum_subset_zero_on_sdiff h
  · intro e he
    have hz : Q.coeff e = 0 := not_not.mp (mt MvPolynomial.mem_support_iff.mpr
      (mem_sdiff.mp he).2)
    simp [hz]
  intro e _
  rw [atOne_monomial,MvPolynomial.coeff_monomial]

theorem tpow_map {Y B C : Type} [CommSemiring B] [CommSemiring C] (P : Y → B)
    (φ : B →+* C) (n : ℕ) : φ ∘ tpow P n = tpow (φ ∘ P) n := by
  funext x; simp [tpow,tpi]

theorem slice_coeff {P : X → MvPolynomial ν A} {Q : X → MvPolynomial (Option ν) A}
    (h : atOne A ν ∘ Q = P) (n : ℕ) {U : Finset (Option ν →₀ ℕ)}
    (hU : ∀ x, (tpow Q n x).support ⊆ U) (m : ν →₀ ℕ) :
    coeff (tpow P n) m = ∑ e ∈ U with e.some = m, coeff (tpow Q n) e := by
  rw [← h,← tpow_map]
  funext x
  rw [Finset.sum_apply]
  exact atOne_sum _ (hU x) m

def extend (w : ν → ℝ) : Option ν → ℝ
  | none => 0
  | some j => w j

theorem wt_extend (e : Option ν →₀ ℕ) (w : ν → ℝ) :
    wt e (extend w) = wt e.some w := by
  simp only [wt,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finsupp.sum_option_index]
  · simp [extend]
  · intros; simp
  · intros; simp [add_mul]

structure Shift (K ν : Type) [Field K] where
  t : ℝ
  ht : 0 < t
  q : ℝ
  hq : 0 ≤ q
  w : ν → ℝ
  first : (K →+* ℂ) → Option ν → ℝ
  second : (K →+* ℂ) → ν → ℝ

namespace Shift
variable (d : Shift K ν)

def radius (σ : K →+* ℂ) : Option ν → ℝ :=
  d.t⁻¹ • (d.first σ - extend d.w + d.q • extend (d.second σ - d.w))

omit [NumberField K] in
theorem balance (σ : K →+* ℂ) (e : Option ν →₀ ℕ) :
    d.t * wt e (d.radius σ) =
      wt e (d.first σ) - wt e.some d.w + d.q * (wt e.some (d.second σ) - wt e.some d.w) := by
  simp only [radius,map_smul,smul_eq_mul,map_add,map_sub,wt_extend,
    mul_inv_cancel_left₀ d.ht.ne']

end Shift
end ErdosWoods.Comparison.Orders.Cascade
