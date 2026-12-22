import SelectedNullUnit

/-!
# Two classes of embeddings at the prime two

The twelfth root already in the field supplies i. The element 1+i has
norm √|2| under every embedding, so its two Frobenius errors simultaneously
attain the total contact bound at a strictly positive shift.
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

variable (r : Radicals t E)

def imag : E := r.z^3

theorem imag_sq : r.imag^2 = -1 := by
  rw [imag,← pow_mul]; exact r.neg

def imagInt : 𝓞 E := ⟨r.imag, by
  apply IsIntegral.of_pow (n:=2) (by decide)
  rw [r.imag_sq]
  exact isIntegral_one.neg⟩

theorem imag_sign {K : Type} [Field K] (σ τ : E →+* K) :
    σ r.imag = τ r.imag ∨ σ r.imag = -τ r.imag := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,← map_pow,r.imag_sq,map_neg,map_neg,map_one,map_one]

theorem imag_norm (τ : E →+* ℂ_[p]) : ‖τ r.imag‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [←norm_pow,← map_pow,r.imag_sq,map_neg,map_one,norm_neg,norm_one,one_pow]

theorem imag_shift (τ : E →+* ℂ_[p]) (hp : p.val = 2) :
    ‖1+τ r.imag‖^2 = ‖(p.val:ℂ_[p])‖ ∧ ‖1-τ r.imag‖^2 = ‖(p.val:ℂ_[p])‖ := by
  have he : (τ r.imag)^2 = -1 := by rw [← map_pow,r.imag_sq,map_neg,map_one]
  have h₁ : (1+τ r.imag)^2 = 2*(τ r.imag) := by linear_combination he
  have h₂ : (1-τ r.imag)^2 = -(2*(τ r.imag)) := by linear_combination he
  rw [← norm_pow,← norm_pow,h₁,h₂,show (p.val:ℂ_[p]) = 2 by exact_mod_cast hp,norm_neg,norm_mul,r.imag_norm,mul_one]
  exact ⟨rfl,rfl⟩

variable (Q : Prism p E) (s : ℕ) (τ : E →+* ℂ_[p])

def otherside := univ.filter fun σ : E →+* ℂ_[p] => σ r.imag ≠ τ r.imag

def difference (x : ℂ_[p]) := Q.of (1+r.imagInt) - Q.teich s x

theorem difference_at (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    Q.ev (s,τ) (r.difference Q s x) = (1+τ r.imag)-x := by
  rw [difference,map_sub,Q.ev_of,Q.ev_teich _ _ _ hx]
  simp only [map_add,map_one]
  rfl

theorem difference_upper (hp : p.val = 2) (x : ℂ_[p]) (hx : ‖x‖^2 = ‖(p.val:ℂ_[p])‖)
    {n : ℕ} (hn : 0 < n) :
    ‖Q.ev (s+n,τ) (r.difference Q s x)‖^2 = ‖(p.val:ℂ_[p])‖ := by
  have pos : 0 < ‖x‖ := by nlinarith [Fontaine.normP_pos p,norm_nonneg x]
  have lt : ‖x‖ < 1 := by nlinarith [norm_p_lt_one p ℂ_[p]]
  have hs := (r.imag_shift τ hp).1
  have eq : ‖1+τ r.imag‖ = ‖x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs.trans hx.symm)
  have hl : ‖x^(p.val^n)‖ < ‖1+τ r.imag‖ := by
    rw [norm_pow,eq]
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ pos lt
      (one_lt_pow₀ p.prop.one_lt hn.ne')
  rw [difference,map_sub,Q.ev_of,Q.teich_consistent (Q.isTeich_teich ..) s n τ τ,
    Q.ev_teich _ _ _ lt.le]
  simp only [map_add,map_one]
  change ‖1+τ r.imag-x^(p.val^n)‖^2 = _
  rw [Fontaine.norm_sub_of_lt hl,hs]
end ErdosWoods.Comparison.Orders.Radicals
