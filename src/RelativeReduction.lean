import RelativeRamified
import OAI.NumberTheory.Beal.Jets.PrismLift
import Grid.Comparison.SixFrobenius

/-!
# Reduction of integral readings modulo p

Keep the quotient by p itself. Its nilpotents are needed for a
gain of one full valuation unit in the shared-slot calculation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
  (dvd_iff_norm_le norm_p_integers norm_p_lt_one norm_p)
variable {p : Nat.Primes}

abbrev ModP (p : Nat.Primes) := OC p ⧸ Ideal.span {(p.val:OC p)}

def red (p : Nat.Primes) : OC p →+* ModP p := Ideal.Quotient.mk _

theorem red_zero (a : OC p) :
    red p a = 0 ↔ ‖(a:ℂ_[p])‖ ≤ ‖(p.val:ℂ_[p])‖ := by
  unfold red
  rw [Ideal.Quotient.eq_zero_iff_dvd,dvd_iff_norm_le,norm_p_integers,norm_p]
  rfl

theorem red_eq (a b : OC p) :
    red p a = red p b ↔ ‖(a:ℂ_[p]) - (b:ℂ_[p])‖ ≤ ‖(p.val:ℂ_[p])‖ := by
  rw [← sub_eq_zero,← map_sub,red_zero]
  rfl

instance (p : Nat.Primes) : Nontrivial (ModP p) := by
  refine ⟨1,0,?_⟩
  intro e
  have h := (red_zero (p:=p) 1).mp ((map_one _).trans e)
  change ‖(1:ℂ_[p])‖ ≤ _ at h
  rw [norm_one] at h
  exact (norm_p_lt_one _ _).not_ge h

instance (p : Nat.Primes) : CharP (ModP p) p.val := by
  rw [CharP.charP_iff_prime_eq_zero p.prop,← map_natCast (red p)]
  exact (Ideal.Quotient.eq_zero_iff_dvd ..).mpr dvd_rfl

theorem red_iff (a : OC p) : red p a = 0 ↔ VBound p.val (a:ℂ_[p]) 1 := by
  rw [red_zero,exact_prime]
  rfl

theorem dvd_power (a : OC p) (k : ℕ) :
    (p.val:OC p)^k ∣ a ↔ VBound p.val (a:ℂ_[p]) k := by
  rw [dvd_iff_norm_le,norm_pow,norm_p_integers,inv_pow]
  unfold VBound
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

variable {K : Type} [Field K] [NumberField K]

def integral (P : Prism p K) (i : Slot p K) : P.R →+* OC p :=
  (P.ev i).codRestrict _ (P.norm_ev_le_one i)

@[simp] theorem coe_integral (P : Prism p K) (i : Slot p K) (x : P.R) :
    (integral P i x : ℂ_[p]) = P.ev i x := rfl

theorem frobenius (P : Prism p K) (s n : ℕ) (σ τ : K →+* ℂ_[p])
    (h : VBound p.val (P.ev (s+n,τ) (P.eta (s,σ))) 1) (x : P.R) :
    red p (integral P (s+n,τ) x) = red p (integral P (s,σ) x)^(p.val^n) := by
  rw [← map_pow,red_eq,exact_prime]
  exact (frobenius_bound P s n σ τ x).trans h

#print axioms frobenius
end ErdosWoods.Comparison.Orders.Relative
