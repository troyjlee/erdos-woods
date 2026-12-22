import SelectedNullDyadic
import SelectedNullUnramified
import SpectralLevels

/-!
# Absolute contact eigenvalues

Both modes are exact at every pair of levels. At equal levels the twisted
eigenvalue is the absolute different less the quadratic different of ℚ(i).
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

variable (r : Radicals t E) (Q : Prism p E) (s n : ℕ) (ι τ : E →+* ℂ_[p])

theorem dyadic_projection (hp : p.val = 2) :
    ∑ σ, r.ink ι σ * contact Q (s+n,τ) (s,σ) =
      r.ink ι τ * ((∑ σ, contact Q (s+n,τ) (s,σ)) -
        2 * ((if n=0 then 1 else 1/2) * log p.val / (p.val:ℝ)^(s+n))) := by
  have ho : ∑ σ ∈ r.otherside τ, contact Q (s+n,τ) (s,σ) =
      (if n=0 then 1 else 1/2) * log p.val / (p.val:ℝ)^(s+n) := by
    have ho := Haar.discount Q _ (r.opposite_valuation Q s τ hp n)
    rw [opposite,Q.w_prod] at ho
    · exact ho
    intro σ hσ
    exact Q.ev_eta_ne (fun e => (mem_filter.mp hσ).2
      (congrArg (fun j : Slot p E => j.2 r.imag) e.symm))
  rw [← ho,otherside,sum_filter,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [r.ink_compare ι σ τ]
  by_cases e : σ r.imag = τ r.imag <;> simp [e]
  ring

theorem ink_earlier (hn : 0 < n) :
    ∑ σ, r.ink ι σ * contact Q (s+n,τ) (s,σ) =
      r.ink ι τ * Mode.twisted.char (p.val ^ n) * (log p.val / (p.val:ℝ)^(s+n)) := by
  have h := earlier_sum Q τ (show s<s+n by omega)
  by_cases hp : p.val = 2
  · have hc : Mode.twisted.char (p.val^n) = 0 := by
      have hd := dvd_pow (show 2 ∣ p.val by rw [hp]) hn.ne'
      simp only [Mode.char]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [r.dyadic_projection Q s n ι τ hp,h,ite_eq_right hn.ne',hc]
    ring
  rw [r.odd_projection Q s n ι τ hp,h]

def quarterDiff (p : Nat.Primes) : ℝ := if p.val = 2 then log 4 else 0

variable [IsGalois ℚ E]

theorem ink_same (hh : Homogeneous Q) :
    ∑ σ, r.ink ι σ * contact Q (s,τ) (s,σ) =
      r.ink ι τ * ((different p E - quarterDiff p) / (p.val:ℝ)^s) := by
  have he : (∑ σ, contact Q (s,τ) (s,σ)) = different p E / (p.val:ℝ)^s :=
    (contact_sum Q (s,τ)).trans (hh.coeta _)
  by_cases hp : p.val = 2
  · have h₂ : log 4 = 2 * log p.val := by
      rw [hp,show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
    have h := r.dyadic_projection Q s 0 ι τ hp
    rw [Nat.add_zero,he,ite_eq_left rfl] at h
    rw [h,quarterDiff,ite_eq_left hp,h₂]
    ring
  have h := r.odd_projection Q s 0 ι τ hp
  rw [Nat.add_zero,he] at h
  rw [h,quarterDiff,ite_eq_right hp]
  simp [Mode.char]

#print axioms ink_earlier
#print axioms ink_same
end ErdosWoods.Comparison.Orders.Radicals
