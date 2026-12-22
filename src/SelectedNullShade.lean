import SelectedNullSides
import SelectedHomogeneous

/-!
# Sign on the fourth roots of unity

The two classes have equal size. Complex conjugation exchanges them,
regardless of the embedding used to define conjugation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Relative Descent
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open scoped ComplexConjugate
variable (r : Radicals t E) {K : Type} [Field K]

/-- The positive component is indexed by the nontrivial hand, as on the board. -/
def shade (g : Gal(E/ℚ)) := decide (g r.imag ≠ r.imag)

def ink (ι σ : E →+* K) : ℝ := if σ r.imag = ι r.imag then -1 else 1

def color (g : Gal(E/ℚ)) : ℝ := if r.shade g then 1 else -1

theorem ink_comp (ι : E →+* K) (g : Gal(E/ℚ)) :
    r.ink ι (ι.comp g.toRingHom) = r.color g := by
  simp [ink,color,shade,ι.injective.eq_iff]

theorem color_square (g : Gal(E/ℚ)) : r.color g ^ 2 = 1 := by
  unfold color
  split <;> norm_num

theorem imag_ne : r.imag ≠ -r.imag := by
  intro e
  have h : r.imag = 0 :=
    (mul_eq_zero.mp (show (2:E)*r.imag = 0 by linear_combination e)).resolve_left (by norm_num)
  have hs := r.imag_sq
  rw [h] at hs
  norm_num at hs

theorem imag_or (g : Gal(E/ℚ)) : g r.imag = r.imag ∨ g r.imag = -r.imag :=
  r.imag_sign g.toRingHom (RingHom.id _)

theorem ink_compare (ι σ τ : E →+* K) :
    r.ink ι σ = if σ r.imag = τ r.imag then r.ink ι τ else -r.ink ι τ := by
  by_cases h : σ r.imag = τ r.imag
  · simp [ink,h]
  rcases r.imag_sign σ ι with h₁|h₁ <;> rcases r.imag_sign τ ι with h₂|h₂
  · exact (h (h₁.trans h₂.symm)).elim
  · rw [ite_eq_right h,ink,ink,ite_eq_left h₁,ite_eq_right (fun e => h (h₁.trans e.symm))]
  · rw [ite_eq_right h,ink,ink,ite_eq_left h₂,ite_eq_right (fun e => h (e.trans h₂.symm)),neg_neg]
  · exact (h (h₁.trans h₂.symm)).elim

theorem swapped (g c : Gal(E/ℚ)) (σ : E →+* ℂ)
    (hc : ∀ x, σ (c x) = conj (σ x)) : r.shade (c*g) = !r.shade g := by
  have ht : σ (g r.imag) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow,← map_pow,r.imag_sq,map_neg,map_neg,map_one,map_one,Complex.I_sq]
  have he : (c*g) r.imag = -g r.imag := by
    apply σ.injective
    rw [AlgEquiv.mul_apply,hc,map_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h <;> simp [h]
  rcases r.imag_or g with h|h <;> simp [shade,he,h,r.imag_ne.symm]

variable [IsGalois ℚ E]

theorem flips : ∃ g : Gal(E/ℚ), g r.imag = -r.imag := by
  have hr : r.imag ∉ (⊥ : IntermediateField ℚ E) := by
    intro h
    obtain ⟨q,he⟩ := IntermediateField.mem_bot.mp h
    have hq : q^2 = -1 := by
      apply (algebraMap ℚ E).injective
      rw [map_pow,he,r.imag_sq,map_neg,map_one]
    linarith [sq_nonneg q]
  have hn := mt (IsGalois.mem_bot_iff_fixed (F := ℚ) r.imag).mpr hr
  obtain ⟨g,hg⟩ := not_forall.mp hn
  exact ⟨g,(r.imag_or g).resolve_left hg⟩

theorem color_zero : ∑ g, r.color g = 0 := by
  obtain ⟨h,hh⟩ := r.flips
  have flip (g : Gal(E/ℚ)) : r.color (g*h) = -r.color g := by
    rcases r.imag_or g with he|he <;>
      simp [color,shade,AlgEquiv.mul_apply,hh,he,r.imag_ne.symm]
  have he := Equiv.sum_comp (Equiv.mulRight h) r.color
  change ∑ g, r.color (g*h) = ∑ g, r.color g at he
  simp_rw [flip,Finset.sum_neg_distrib] at he
  linarith

#print axioms swapped
#print axioms color_zero
end ErdosWoods.Comparison.Orders.Radicals
