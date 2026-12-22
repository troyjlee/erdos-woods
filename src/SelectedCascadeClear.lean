import SelectedCascadePowers
import OAI.NumberTheory.Beal.Gauss.Box
import OAI.NumberTheory.Beal.Gauss.Descent

/-!
# Uniform denominator for the deformed coefficient families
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
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Fintype X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}

section
variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem clear_set (U : Finset A) :
    ∃ d : ℕ, 0 < d ∧ ∀ x ∈ U, IsIntegral ℤ ((d:A)*x) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x U _ ih =>
    obtain ⟨d,hd,hU⟩ := ih
    obtain ⟨b,hb,hx⟩ := denominator x
    refine ⟨d*b.natAbs,Nat.mul_pos hd (Int.natAbs_pos.mpr hb),fun y hy => ?_⟩
    rw [Nat.cast_mul]
    rcases mem_insert.mp hy with rfl | h
    · rw [mul_assoc]
      apply (isIntegral_natCast d).mul
      rw [← nsmul_eq_mul,← natCast_zsmul,Int.natCast_natAbs]
      rcases le_total 0 b with hp|hp
      · rwa [abs_of_nonneg hp,zsmul_eq_mul]
      rw [abs_of_nonpos hp,neg_smul,zsmul_eq_mul]
      exact hx.neg
    · rw [mul_comm (d:A),mul_assoc]
      exact (isIntegral_natCast _).mul (hU y h)

theorem clear_all {ι : Type} [Fintype ι] (Q : ι → X → MvPolynomial ν A) :
    ∃ D : ℕ, 0 < D ∧ ∀ j x, MvPolynomial.C (D:A) * Q j x ∈ intPoly ν A := by
  let U := univ.biUnion fun z : ι × X => (Q z.1 z.2).support.image
    (fun e => (Q z.1 z.2).coeff e)
  obtain ⟨D,hD,h⟩ := clear_set U
  refine ⟨D,hD,fun j x => ?_⟩
  rw [(Q j x).as_sum,mul_sum]
  refine (intPoly ν A).sum_mem fun e he => ?_
  rw [MvPolynomial.C_mul_monomial,MvPolynomial.monomial_eq]
  apply (intPoly ν A).mul_mem
  · exact intPoly_C (h _ (mem_biUnion.mpr ⟨(j,x),mem_univ _,mem_image_of_mem _ he⟩))
  · exact (intPoly ν A).prod_mem fun i _ => (intPoly ν A).pow_mem (intPoly_X i) _

end

variable {Q : X → MvPolynomial ν A} {D : ℕ}

omit [Fintype X] in
theorem clear_coefficient (h : ∀ x, MvPolynomial.C (D:A) * Q x ∈ intPoly ν A)
    (n : ℕ) (e : ν →₀ ℕ) (x : Fin n → X) :
    IsIntegral ℤ ((D:A)^n * coeff (tpow Q n) e x) := by
  have he : tpow (fun y => MvPolynomial.C (D:A) * Q y) n x =
      MvPolynomial.C ((D:A)^n) * tpow Q n x := by
    simp [tpow,tpi,Finset.prod_mul_distrib]
  have hi := int_coeff_pow (P:=fun y => MvPolynomial.C (D:A) * Q y) h n e x
  unfold coeff at *
  rw [he] at hi
  simpa only [MvPolynomial.coeff_C_mul] using hi

variable [CharZero A] [Algebra.IsAlgebraic ℚ A]

theorem torus_zero (i : K →+* A) (Q : X → MvPolynomial ν A) :
    ∃ R : ℝ, PolyArch i Q (fun _ _ => 0) (fun _ => R) := by
  let T : (Σ x : X, (Q x).support) → A := fun y => (Q y.1).coeff y.2
  obtain ⟨b,hb⟩ := exists_arch i T
  obtain ⟨R,hR⟩ := Finite.bddAbove_range b
  refine ⟨R,fun τ z hz => ?_⟩
  refine le_trans ?_ ((hb τ).trans (exp_le_exp.mpr (hR (Set.mem_range_self _))))
  rw [anorm,Fintype.sum_sigma]
  refine sum_le_sum fun x _ => ?_
  rw [expand (D:=(Q x).support) (subset_refl _)]
  refine (norm_sum_le ..).trans (sum_le_sum fun e _ => ?_)
  have h1 : ‖mon e.val z‖ = 1 := by
    simp [mon,Finsupp.prod,norm_prod,hz]
  rw [norm_mul,h1,one_mul]

theorem torus_family (i : K →+* A) {ι : Type} [Finite ι] (Q : ι → X → MvPolynomial ν A) :
    ∃ R : ℝ, ∀ j, PolyArch i (Q j) (fun _ _ => 0) (fun _ => R) := by
  choose b hb using fun j => torus_zero i (Q j)
  obtain ⟨R,hR⟩ := Finite.bddAbove_range b
  exact ⟨R,fun j τ z hz => (hb j τ z hz).trans (exp_le_exp.mpr
    (hR (Set.mem_range_self j)))⟩

end ErdosWoods.Comparison.Orders.Cascade
