import SelectedNullHigher

/-!
# Twisted column sums

This computes the term where the auxiliary line occurs at the later
shift and the test is arbitrary on the earlier shift.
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


open Relative
open ErdosWoods.Comparison.Orders.Symmetric (contact_comm)
variable (r : Radicals t E) (Q : Prism p E) (s n : ℕ) (ι τ : E →+* ℂ_[p])

theorem ink_later (hn : 0 < n) :
    ∑ σ, r.ink ι σ * contact Q (s,τ) (s+n,σ) =
      r.ink ι τ * Mode.twisted.char (p.val ^ n) * (log p.val / (p.val:ℝ)^(s+n)) := by
  have h := later_sum Q s n τ hn
  by_cases hp : p.val = 2
  · have hc : Mode.twisted.char (p.val^n) = 0 := by
      have hd := dvd_pow (show 2 ∣ p.val by rw [hp]) hn.ne'
      simp only [Mode.char]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have ho : ∑ σ ∈ r.otherside τ, contact Q (s,τ) (s+n,σ) =
        1/2 * log p.val / (p.val:ℝ)^(s+n) := by
      have ho := r.later_opposite Q s n τ hp hn
      rw [opposite,Q.w_prod] at ho
      · exact ho
      intro σ hσ
      exact Q.ev_eta_ne (fun e => (mem_filter.mp hσ).2
        (congrArg (fun j : Slot p E => j.2 r.imag) e.symm))
    have hz := congrArg (fun x : ℝ => r.ink ι τ * (x -
      2 * ∑ σ ∈ r.otherside τ, contact Q (s,τ) (s+n,σ))) h
    rw [hc,← show r.ink ι τ * (log p.val / (p.val:ℝ)^(s+n) -
      2 * ∑ σ ∈ r.otherside τ, contact Q (s,τ) (s+n,σ)) =
      r.ink ι τ * 0 * (log p.val / (p.val:ℝ)^(s+n)) by rw [ho];ring,← hz]
    rw [otherside,sum_filter,mul_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [r.ink_compare ι σ τ]
    by_cases e : σ r.imag = τ r.imag <;> simp [e]
    ring
  have hc : Mode.twisted.char (p.val^n)^2 = 1 := by
    obtain ⟨m,hm⟩ := (p.prop.odd_of_ne_two hp).pow (n:=n)
    rcases (show p.val^n%4=1 ∨ p.val^n%4=3 by omega) with hl|hl <;>
      norm_num [Mode.char,hl]
  rw [← h,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases he : r.ink ι τ = r.ink ι σ * Mode.twisted.char (p.val^n)
  · rw [he,mul_assoc (r.ink ι σ),← sq,hc,mul_one]
  rw [contact_comm,r.mismatch Q s n ι σ τ hp he,mul_zero,mul_zero]

#print axioms ink_later
end ErdosWoods.Comparison.Orders.Radicals
