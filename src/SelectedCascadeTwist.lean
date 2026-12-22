import SelectedCascadePolynomial

/-!
# Finite rotations of the variables

The phase alphabet permits arbitrary roots of unity and leaves the
specialization variable fixed. Invariance of the polynomial price
does not require integrality of the deformed coefficients.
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
variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]
 {i : K →+* A} {S : Gauss.System i} {L : Layout Plane X}
 {s : Finset Plane} {T : X → A}
variable {ν : Type}

structure Twist (A ν : Type) [Field A] where
  mul : ν → A
  unit : ∀ j, ∃ n : ℕ, 0 < n ∧ mul j ^ n = 1

namespace Twist
variable (a : Twist A ν) {B : Type} [Field B]

def lift : Twist A (Option ν) where
  mul := fun u => u.elim 1 a.mul
  unit j := by cases j with
    | none => exact ⟨1,one_pos,one_pow _⟩
    | some k => exact a.unit k

def inv : Twist A ν where
  mul := fun j => (a.mul j)⁻¹
  unit j := by
    obtain ⟨n,hn,e⟩ := a.unit j
    exact ⟨n,hn,by rw [inv_pow,e,inv_one]⟩

theorem ne (j : ν) : a.mul j ≠ 0 := by
  obtain ⟨n,hn,h⟩ := a.unit j
  intro e
  simp [e,zero_pow hn.ne'] at h

theorem integral (j : ν) : IsIntegral ℤ (a.mul j) := by
  obtain ⟨n,hn,h⟩ := a.unit j
  exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

theorem norm_eq (e : A →+* ℂ) (j : ν) : ‖e (a.mul j)‖ = 1 := by
  obtain ⟨n,hn,h⟩ := a.unit j
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
  rw [← norm_pow,← map_pow,h,map_one,norm_one,one_pow]

open MvPolynomial

def act : MvPolynomial ν A →+* MvPolynomial ν A :=
  eval₂Hom C (fun j => C (a.mul j) * MvPolynomial.X j)

def rotate (e : A →+* B) (z : ν → B) (j : ν) := e (a.mul j) * z j

theorem eval (e : A →+* B) (z : ν → B) (P : MvPolynomial ν A) :
    eval₂Hom e z (a.act P) = eval₂Hom e (a.rotate e z) P := by
  have h : (eval₂Hom e z).comp a.act = eval₂Hom e (a.rotate e z) := by
    apply MvPolynomial.ringHom_ext <;> simp [act,rotate]
  exact DFunLike.congr_fun h P

omit [Finite X] in
theorem undo (P : X → MvPolynomial ν A) : a.inv.act ∘ a.act ∘ P = P := by
  have h : a.inv.act.comp a.act = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> simp [act,inv,← mul_assoc,← MvPolynomial.C_mul,a.ne]
  exact funext fun x => DFunLike.congr_fun h (P x)

theorem specialize (P : MvPolynomial (Option ν) A) :
    atOne A ν (a.lift.act P) = a.act (atOne A ν P) := by
  have h : (atOne A ν).comp a.lift.act = a.act.comp (atOne A ν) := by
    apply MvPolynomial.ringHom_ext
    · simp [act]
    · intro j;cases j <;> simp [act,lift]
  exact DFunLike.congr_fun h P

theorem integral_act {P : MvPolynomial ν A} (h : P ∈ intPoly ν A) :
    a.act P ∈ intPoly ν A := by
  rw [act,expand le_rfl]
  apply (intPoly ν A).sum_mem
  intro m _
  refine (intPoly ν A).mul_mem ?_ (intPoly_C (intPoly_coeff h _))
  exact (intPoly ν A).prod_mem fun j _ => (intPoly ν A).pow_mem
    ((intPoly ν A).mul_mem (intPoly_C (a.integral j)) (intPoly_X j)) _

variable {P : X → MvPolynomial ν A}

omit [Finite X] in
theorem act_ne (hP : P ≠ 0) : a.act ∘ P ≠ 0 := by
  intro h; apply hP
  rw [← a.undo P,h]
  ext; simp

variable [Finite ν] {r : Arena A B} {p : PriceAt B}

theorem poly_le (hp : Good r p) (hP : P ≠ 0) (L : Layout Plane X) (w : ν → ℝ) :
    poly r p L (a.act ∘ P) w ≤ poly r p L P w := by
  have e : r.eval w ∘ a.act ∘ P =
      eval₂Hom r.emb (a.rotate r.emb (r.x w)) ∘ P := funext fun _ => a.eval ..
  have hz (j : ν) : p.av (a.rotate r.emb (r.x w) j) = exp (-(w j)) := by
    obtain ⟨n,hn,h⟩ := a.unit j
    have hu : p.av (r.emb (a.mul j)) = 1 := by
      apply (pow_left_inj₀ (p.av.nonneg _) zero_le_one hn.ne').mp
      rw [← map_pow,← map_pow,h,map_one,map_one,one_pow]
    rw [rotate,map_mul,hu,one_mul,hp.generic.av_x]
  have hne := eval_ne (hp.inj w) (a.act_ne hP)
  rw [e] at hne
  rw [poly,e]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,d,u,hu⟩ := extract_eval _ _ _ _ hz L hne (half_pos he)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr u.pos)
  linarith only [hu,u.le hp w]

theorem poly_eq (hp : Good r p) (hP : P ≠ 0) (L : Layout Plane X) (w : ν → ℝ) :
    poly r p L (a.act ∘ P) w = poly r p L P w := by
  refine le_antisymm (a.poly_le hp hP L w) ?_
  simpa only [a.undo] using a.inv.poly_le hp (a.act_ne hP) L w

end Twist
end ErdosWoods.Comparison.Orders.Cascade
