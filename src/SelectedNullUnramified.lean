import SelectedNullShade
import SelectedNullEnergy
import RelativeOrdinary

/-!
# Odd-prime sign projection

For odd primes the two values of i differ by a unit, and any nonzero
contact matches them under the power pⁿ. This includes coincident levels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Relative (integral_bound norm_other)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable (r : Radicals t E) (Q : Prism p E) (s n : ℕ) (ι τ σ : E →+* ℂ_[p])

theorem imag_mod_four (a : ℕ) : σ r.imag ^ a = σ r.imag ^ (a % 4) := by
  have h : σ r.imag ^ 4 = 1 := by
    rw [show 4 = 2*2 by decide,pow_mul,← map_pow,r.imag_sq,map_neg,map_one]
    norm_num
  calc
    _ = σ r.imag ^ (a % 4 + 4*(a / 4)) := congrArg _ (Nat.mod_add_div _ _).symm
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem imag_power (hp : p.val ≠ 2)
    (h : r.ink ι σ ≠ r.ink ι τ * Mode.twisted.char (p.val^n)) :
    σ r.imag ^ (p.val^n) = -τ r.imag := by
  obtain ⟨a,hm⟩ := (p.prop.odd_of_ne_two hp).pow (n:=n)
  have hr : p.val^n % 4 = 1 ∨ p.val^n % 4 = 3 := by omega
  rw [r.ink_compare ι σ τ,Mode.char] at h
  rw [r.imag_mod_four σ]
  rcases hr with he|he
  · rw [he,pow_one]
    exact (r.imag_sign σ τ).resolve_left (fun ha => h (by simp [ha,he]))
  have hh : σ r.imag = τ r.imag := by
    by_contra ha
    exact h (by simp [ha,he])
  rw [he,show 3=2+1 by decide,pow_succ,← map_pow,r.imag_sq,map_neg,map_one,neg_one_mul,hh]

theorem mismatch (hp : p.val ≠ 2)
    (h : r.ink ι σ ≠ r.ink ι τ * Mode.twisted.char (p.val^n)) :
    contact Q (s+n,τ) (s,σ) = 0 := by
  have he : ‖Q.ev (s+n,τ) (Q.eta (s,σ))‖ = 1 := by
    refine le_antisymm (Q.norm_ev_le_one ..) ?_
    have hp' : 2 < p.val := Nat.lt_of_le_of_ne p.prop.two_le hp.symm
    have h₂ : ‖(2:ℂ_[p])‖ = 1 := by simpa using norm_other Nat.prime_two hp'
    have hu := integral_bound Q s n σ τ r.imagInt
    change ‖τ r.imag-σ r.imag ^ (p.val^n)‖ ≤ _ at hu
    rwa [r.imag_power n ι τ σ hp h,sub_neg_eq_add,← two_mul,norm_mul,h₂,r.imag_norm,one_mul] at hu
  simp [contact,Prism.w,he]

theorem odd_projection (hp : p.val ≠ 2) :
    ∑ σ, r.ink ι σ * contact Q (s+n,τ) (s,σ) =
    r.ink ι τ * Mode.twisted.char (p.val^n) * ∑ σ, contact Q (s+n,τ) (s,σ) := by
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : r.ink ι σ = r.ink ι τ * Mode.twisted.char (p.val^n)
  · rw [h]
  rw [r.mismatch Q s n ι τ σ hp h,mul_zero,mul_zero]

#print axioms odd_projection
end ErdosWoods.Comparison.Orders.Radicals
