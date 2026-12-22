import RelativeRamified
import SelectedFibre

/-!
# Unit detection across Frobenius shifts

At every embedding, the next Fontaine parameter has absolute value strictly
less than one. If an element evaluates to units at all embeddings of the
next shift, it already evaluates to units at the original shift.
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

variable (Q : Prism p E) (s : ℕ) (τ : E →+* ℂ_[p])

theorem next_parameter :
    ‖Q.ev (s,τ) (Q.xi (s+1))‖ < 1 := by
  rw [Q.xi_def,map_sub,map_natCast,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt (norm_p_lt_one _ _) ?_)
  rw [norm_neg]
  have h := Q.teich_consistent (Q.isTeich_teich (s+1) p.val) s 1 τ τ
  rw [Q.ev_teich _ _ _ (norm_p_lt_one _ _).le] at h
  have hl := norm_p_lt_one p ℂ_[p]
  rw [h,norm_pow] at hl
  exact lt_of_not_ge fun he => hl.not_ge (one_le_pow₀ he)

theorem unit_descend (x : Q.R)
    (hu : ∀ σ, ‖Q.ev (s+1,σ) x‖ = 1) :
    ‖Q.ev (s,τ) x‖ = 1 := by
  obtain ⟨σ,hσ⟩ : ∃ σ, ‖Q.ev (s,τ) (Q.eta (s+1,σ))‖ < 1 := by
    by_contra! h
    have hn := next_parameter Q s τ
    rw [Q.xi_eq_prod,map_prod,norm_prod] at hn
    exact hn.not_ge (one_le_prod₀ fun σ _ => h σ)
  let y := Q.teich (s+1) (Q.ev (s+1,σ) x)
  have hy : Q.ev (s+1,σ) y = Q.ev (s+1,σ) x :=
    Q.ev_teich _ _ _ (Q.norm_ev_le_one ..)
  have hn : ‖Q.ev (s,τ) y‖ = 1 := by
    have h := Q.teich_consistent (show Q.isTeich y from Q.isTeich_teich ..) s 1 τ σ
    have hu' := hu σ
    rw [← hy,h,norm_pow] at hu'
    refine le_antisymm (Q.norm_ev_le_one ..) (le_of_not_gt fun hl => ?_)
    exact (pow_lt_one₀ (norm_nonneg _) hl (pow_ne_zero _ p.prop.ne_zero)).ne hu'
  have hc := (kernel_bound Q (s+1,σ) (s,τ) (x:=y-x) (by rw [map_sub,hy,sub_self])).trans_lt hσ
  rw [← hn] at hc
  simpa only [map_sub,sub_sub_cancel,hn] using Fontaine.norm_sub_of_lt hc

#print axioms unit_descend
end ErdosWoods.Comparison.Orders.Radicals
