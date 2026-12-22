import SelectedNullProjection
import SpectralBatches

/-!
# Full-level absolute contact and the two scalar modes

The profiles on the two levels can be signed and unrelated. Taking
equal profiles computes a self-interaction, taking different ones gives
the factors for polarization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
open Relative (extend)
variable [IsGalois ℚ E] (r : Radicals t E) (v : FinPlace E) (P : Prism v.resPrime E)


def component (k : Mode) (f : Bool → ℝ) : ℝ := (f true + k.sign*f false)/2

omit [IsGalois ℚ E] in
theorem decompose (g : Gal(E/ℚ)) (f : Bool → ℝ) :
    f (r.shade g) = component .principal f + r.color g * component .twisted f := by
  unfold color
  cases h : r.shade g <;> norm_num [component,Mode.sign] <;> ring

theorem color_mul (f g : Bool → ℝ) :
    (∑ σ, f (r.shade σ) * g (r.shade σ)) =
      Fintype.card Gal(E/ℚ) * (component .principal f * component .principal g +
        component .twisted f * component .twisted g) := by
  let u := component .principal f
  let w := component .twisted f
  let u' := component .principal g
  let w' := component .twisted g
  have h (σ : Gal(E/ℚ)) : f (r.shade σ) * g (r.shade σ) =
      (u*u' + w*w') + r.color σ * (u*w' + w*u') := by
    rw [r.decompose σ f,r.decompose σ g]
    change (u+r.color σ*w)*(u'+r.color σ*w') = _
    linear_combination w*w' * r.color_square σ
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,r.color_zero,sum_const,card_univ,nsmul_eq_mul,zero_mul,add_zero]

variable (s i : ℕ) (f g : Bool → ℝ)

def levelPair (i s : ℕ) (f g : Bool → ℝ) :=
  ∑ x, ∑ y, f (r.shade x) * (g (r.shade y) * contact P (location v i x) (location v s y))

theorem level_split (a b : ℝ)
    (ha : ∀ τ, ∑ σ, contact P (i,τ) (s,σ) = a)
    (hb : ∀ τ, ∑ σ, r.ink (extend v.embedding) σ * contact P (i,τ) (s,σ) =
      r.ink (extend v.embedding) τ * b) :
    r.levelPair v P i s f g =
      Fintype.card Gal(E/ℚ) * (a * component .principal f * component .principal g +
        b * component .twisted f * component .twisted g) := by
  let u := component .principal f
  let w := component .twisted f
  let u' := component .principal g
  let w' := component .twisted g
  have h (x : Gal(E/ℚ)) :
      (∑ y, f (r.shade x) * (g (r.shade y) * contact P (location v i x) (location v s y))) =
        (a*u*u'+b*w*w') + r.color x * (a*w*u'+b*u*w') := by
    let τ := embeddings (extend v.embedding) x
    have he : ∑ y, contact P (location v i x) (location v s y) = a :=
      (Equiv.sum_comp (embeddings (extend v.embedding)) (fun σ => contact P (i,τ) (s,σ))).trans
        (ha τ)
    have he' : ∑ y, r.color y * contact P (location v i x) (location v s y) = r.color x*b := by
      have hk := (Equiv.sum_comp (embeddings (extend v.embedding))
        (fun σ => r.ink (extend v.embedding) σ * contact P (i,τ) (s,σ))).trans (hb τ)
      have hic (g : Gal(E/ℚ)) :
          r.ink (extend v.embedding) (embeddings (extend v.embedding) g) = r.color g :=
        r.ink_comp _ _
      simp only [τ,hic] at hk
      exact hk
    rw [← mul_sum,r.decompose x f]
    have hex (y : Gal(E/ℚ)) : g (r.shade y) * contact P (location v i x) (location v s y) =
        u' * contact P (location v i x) (location v s y) +
        w' * (r.color y * contact P (location v i x) (location v s y)) := by
      rw [r.decompose y g];unfold u' w';ring
    simp_rw [hex]
    rw [sum_add_distrib,← mul_sum,← mul_sum,he,he']
    change (u+r.color x*w)*(u'*a+w'*(r.color x*b)) = _
    linear_combination b*w*w' * r.color_square x
  rw [levelPair]
  simp_rw [h]
  rw [sum_add_distrib,← sum_mul,r.color_zero,sum_const,card_univ,nsmul_eq_mul,zero_mul,add_zero]


theorem level_earlier (n : ℕ) (hn : 0 < n) :
    r.levelPair v P (s+n) s f g =
      Fintype.card Gal(E/ℚ) * log v.resPrime.val *
        (component .principal f * component .principal g / (v.resPrime.val:ℝ)^(s+n) +
          Mode.twisted.char (v.resPrime.val^n) *
          (component .twisted f * component .twisted g / (v.resPrime.val:ℝ)^(s+n))) := by
  let ι := extend v.embedding
  rw [r.level_split v P s (s+n) f g _ _ (fun τ =>
    earlier_sum P τ (show s < s+n by omega)) (fun τ =>
      (r.ink_earlier P s n ι τ hn).trans (mul_assoc ..))]
  ring

theorem level_same (hh : Homogeneous P) :
    r.levelPair v P s s f g =
      Fintype.card Gal(E/ℚ) *
        (different v.resPrime E *
          (component .principal f * component .principal g / (v.resPrime.val:ℝ)^s) +
          (different v.resPrime E - quarterDiff v.resPrime) *
          (component .twisted f * component .twisted g / (v.resPrime.val:ℝ)^s)) := by
  rw [r.level_split v P s s f g (different v.resPrime E / (v.resPrime.val:ℝ)^s)
    ((different v.resPrime E - quarterDiff v.resPrime) / (v.resPrime.val:ℝ)^s) (fun τ =>
    (contact_sum P (s,τ)).trans (hh.coeta (s,τ))) (fun τ =>
      r.ink_same P s (extend v.embedding) τ hh)]
  ring

#print axioms level_earlier
#print axioms level_same
end ErdosWoods.Comparison.Orders.Radicals
