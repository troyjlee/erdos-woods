import SelectedCascadeTwist
import SelectedCascadeTransfer

/-!
# Average over a common finite collection of torus rotations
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
variable {J : Type} [Fintype J]

namespace Twist
variable (a : J → Twist A ν)

def copies (P : X → MvPolynomial ν A) : (J → X) → MvPolynomial ν A :=
  tpi fun j => (a j).act ∘ P

omit [Fintype X] in
theorem copies_ne {P : X → MvPolynomial ν A} (hP : P ≠ 0) :
    copies a P ≠ 0 := by
  choose x hx using fun j => Function.ne_iff.mp ((a j).act_ne hP)
  exact Function.ne_iff.mpr ⟨x, Finset.prod_ne_zero_iff.mpr fun j _ => hx j⟩

omit [Fintype X] in
theorem specialize_copies (P : X → MvPolynomial (Option ν) A) :
    atOne A ν ∘ copies (fun j => (a j).lift) P = copies a (atOne A ν ∘ P) := by
  funext x
  simp only [copies,tpi,Function.comp_apply,map_prod,specialize]

theorem price [Finite ν] {P : X → MvPolynomial ν A} (hP : P ≠ 0)
    (L : Layout Plane X) {p : PriceAt S.B} (hp : Good S.arena p) (w : ν → ℝ) :
    S.polyProf (Layout.pi fun _ : J => L) (copies a P) p w =
      Fintype.card J * S.polyProf L P p w := by
  have h : S.arena.eval w ∘ copies a P =
      tpi (fun j => S.arena.eval w ∘ ((a j).act ∘ P)) := by funext; simp [copies,tpi]
  rw [System.polyProf,poly,h,p.price.real_tpi _
    (fun j => eval_ne (hp.inj _) ((a j).act_ne hP))]
  change ∑ j, poly S.arena p L ((a j).act ∘ P) w = _
  simp [poly_eq _ hp hP,System.polyProf]
end Twist

namespace Shift
variable {P : X → MvPolynomial ν A} {Q : InfinitePlace K → X → MvPolynomial (Option ν) A}
    {d : Shift K ν} {M : (K →+* ℂ) → ℝ}

def Rotated (d : Shift K ν) (i : K →+* A)
    (Q : InfinitePlace K → X → MvPolynomial (Option ν) A)
    (M : (K →+* ℂ) → ℝ) (a : J → Twist A ν) : Prop :=
  ∀ (τ : A →+* ℂ) (z : Option ν → ℂ),
    (∀ j, ‖z j‖ = exp (d.radius (τ.comp i) j)) →
    ∏ j, anorm τ ((a j).lift.rotate τ z) (Q (InfinitePlace.mk (τ.comp i))) ≤
      exp (Fintype.card J * M (τ.comp i))

theorem rotated [Finite ν] [Nonempty J] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    (hS : Core S) (hP : P ≠ 0) (hi : ∀ x, P x ∈ intPoly ν A)
    (hQ : ∀ v, atOne A ν ∘ Q v = P) {a : J → Twist A ν}
    (ha : d.Rotated i Q M a)
    (L : Layout Plane X) (V : Finset (FinPlace K)) :
    d.Formula S V M (S.polyProf L P) (d.firstCost S L Q)
      (poly S.arena S.cold L P d.w) := by
  let b (j) := (a j).lift
  let Z (v) := Twist.copies b (Q v)
  let L' := Layout.pi fun _ : J => L
  have hz (v) : atOne A ν ∘ Z v = Twist.copies a P :=
    (Twist.specialize_copies a _).trans (congrArg _ (hQ v))
  have ht : d.Torus i Z (fun σ => Fintype.card J * M σ) := by
    intro τ z hw
    unfold Z Twist.copies
    rw [anorm_tpi]
    simpa only [anorm,Function.comp_apply,Twist.eval] using ha τ z hw
  have hu : ∀ x, Twist.copies a P x ∈ intPoly ν A :=
    fun x => (intPoly ν A).prod_mem fun j _ => (a j).integral_act (hi (x j))
  have hw := polynomial hS (Twist.copies_ne a hP) hu hz ht L' V
  refine hw.transfer hS (by positivity) (hS.bounded_poly _) (hS.bounded_poly _) ?_ ?_
  · intro p hp w
    have h := Twist.price a hP L (S:=S) hS.cold_good d.w
    rw [Twist.price a hP L hp,mul_sub]
    exact (congrArg₂ (· - ·) rfl h).le
  intro σ
  have hq (v) : Q v ≠ 0 := fun h => hP ((hQ v).symm.trans (by rw [h]; ext; simp))
  have h := Twist.price a hP L (S:=S) hS.cold_good d.w
  have h' := Twist.price b (hq (InfinitePlace.mk σ)) L (S:=S) hS.cold_good (d.first σ)
  rw [mul_sub]
  exact (congrArg₂ (· - ·) h' h).le

#print axioms rotated
end Shift
end ErdosWoods.Comparison.Orders.Cascade
