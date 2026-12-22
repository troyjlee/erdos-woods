import SpectralPresentation
import OrdersBothAxes

/-!
# The scalar orders of a prepared presentation factor through the fourth-root character
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}


theorem shade_inverse (g : Gal(E/ℚ)) : r.shade g⁻¹ = r.shade g := by
  have he : g.symm r.imag = r.imag ↔ g r.imag = r.imag := by
    rw [← g.injective.eq_iff,AlgEquiv.apply_symm_apply,eq_comm]
  simp [shade,he]

theorem shade_axis (g : Gal(E/ℚ)) : axis r g true = r.shade g := rfl

theorem same_site {g h : Gal(E/ℚ)} (he : r.shade g = r.shade h) (I : F.Piece) :
    (r.pointsAt A F).site (g,I) = (r.pointsAt A F).site (h,I) := by
  simp [pointsAt,Null.Sites.make,he,freq]

variable [IsGalois ℚ E]

def handRep (b : Bool) : Gal(E/ℚ) :=
  if b then r.flips.choose else 1

theorem handRep_spec (b : Bool) : r.shade (r.handRep b) = b := by
  cases b <;> simp [handRep,shade,r.flips.choose_spec,r.imag_ne.symm]

theorem shade_mean (a : Bool → ℝ) :
    ∑ g, a (r.shade g) = Fintype.card Gal(E/ℚ) * ((a false + a true) / 2) := by
  obtain ⟨h,hh⟩ := r.flips
  have e (g : Gal(E/ℚ)) : r.shade (g*h) = !r.shade g := by
    rcases r.imag_or g with he|he <;> simp [shade,AlgEquiv.mul_apply,hh,he,r.imag_ne.symm]
  have hs := Equiv.sum_comp (Equiv.mulRight h) (fun g => a (r.shade g))
  change ∑ g, a (r.shade (g*h)) = _ at hs
  have hsum : ∑ g, (a (r.shade g) + a (r.shade (g*h))) =
      ∑ _g : Gal(E/ℚ), (a false + a true) := by
    refine sum_congr rfl fun g _ => ?_
    rw [e];cases r.shade g <;> simp [add_comm]
  rw [sum_add_distrib,hs,sum_const,card_univ,nsmul_eq_mul] at hsum
  linarith

namespace Settings.Presentation
variable {r F A t} {V : Settings A t m K d Z C}
  {c : Board E F → Board E F → ℝ} {p : ℕ} (P : V.Presentation r F c n p)

omit [IsGalois ℚ E] in
theorem fixed_output (i : P.plan.Out) {g h : Gal(E/ℚ)} (he : r.shade g = r.shade h)
    (I : F.Piece) : P.plan.output (g,I) i = P.plan.output (h,I) i := by
  apply P.cost.fixed i (g,I) (h,I) (r.same_site A F he I) Iff.rfl rfl
  intro f j
  change V.B.apply (fun y => f y j) (r.shade g) I.val.lo =
    V.B.apply (fun y => f y j) (r.shade h) I.val.lo
  rw [he]

def handOrders (i : P.plan.Out) (b : Bool) (I : F.Piece) :=
  P.plan.output (r.handRep b,I) i

theorem from_hand (i : P.plan.Out) (g : Gal(E/ℚ)) (I : F.Piece) :
    P.handOrders i (r.shade g) I = P.plan.output (g,I) i :=
  P.fixed_output i (r.handRep_spec _) I

#print axioms from_hand
end Settings.Presentation
end ErdosWoods.Comparison.Orders.Radicals
