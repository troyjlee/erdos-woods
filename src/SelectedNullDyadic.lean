import SelectedNullSides

/-!
# The ramified quadratic block

We do not need a third comparison prism for ℚ(i). Factor the two errors
of 1+i by the products of the corresponding absolute parameters. Their
quotients are units at every higher shift, hence also at the first one.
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

variable (r : Radicals t E) (Q : Prism p E) (s : ℕ) (τ : E →+* ℂ_[p])

def opposite := ∏ σ ∈ r.otherside τ, Q.eta (s,σ)

theorem opposite_factor (hp : p.val = 2) :
    ∃ x : Q.R, r.difference Q s (1-τ r.imag) = r.opposite Q s τ * x ∧
      ∀ n : ℕ, ∀ σ, ‖Q.ev (s+n,σ) x‖ = 1 := by
  have hp' := norm_p_lt_one p ℂ_[p]
  obtain ⟨h₁,h₂⟩ := r.imag_shift τ hp
  obtain ⟨x,hx⟩ : r.opposite Q s τ ∣ r.difference Q s (1-τ r.imag) := by
    apply fibre_divides
    intro σ hσ
    have he := (r.imag_sign σ τ).resolve_left ((mem_filter.mp hσ).2)
    rw [r.difference_at Q _ σ _ (by nlinarith),he,sub_eq_add_neg,sub_eq_add_neg,add_neg_cancel]
  obtain ⟨y,hy⟩ : (∏ σ ∈ (r.otherside τ)ᶜ, Q.eta (s,σ)) ∣
      r.difference Q s (1+τ r.imag) := by
    apply fibre_divides
    intro σ hσ
    have he : σ r.imag = τ r.imag := by simpa [otherside] using hσ
    rw [r.difference_at Q _ σ _ (by nlinarith),he,sub_self]
  refine ⟨x,hx,?_⟩
  have hxy : r.difference Q s (1-τ r.imag) * r.difference Q s (1+τ r.imag) =
      Q.xi s * (x*y) := by
    rw [hx,hy,mul_mul_mul_comm,opposite,prod_mul_prod_compl,Q.xi_eq_prod]
  have hu (n : ℕ) (hn : 0 < n) (σ : E →+* ℂ_[p]) :
      ‖Q.ev (s+n,σ) x‖ = 1 := by
    have h := congrArg (fun z => ‖Q.ev (s+n,σ) z‖^2) hxy
    simp only [map_mul,norm_mul,mul_pow,norm_parameter Q s n σ hn,
      r.difference_upper Q s σ hp _ h₁ hn,r.difference_upper Q s σ hp _ h₂ hn] at h
    have h₀ := Fontaine.normP_pos p
    have hl := mul_left_cancel₀ (pow_ne_zero 2 h₀.ne')
      (show ‖(p.val:ℂ_[p])‖^2 * (1:ℝ) = ‖(p.val:ℂ_[p])‖^2 *
        (‖Q.ev (s+n,σ) x‖ * ‖Q.ev (s+n,σ) y‖)^2 by rw [mul_one,sq,mul_pow];rw [sq] at h;exact h)
    have hm := (sq_eq_sq₀ (show (0:ℝ) ≤ 1 by norm_num)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ((one_pow 2).trans hl)
    exact le_antisymm (Q.norm_ev_le_one ..) (hm.trans_le
      (mul_le_of_le_one_right (norm_nonneg _) (Q.norm_ev_le_one ..)))
  intro n σ
  by_cases hn : n = 0
  · rw [hn,add_zero]; exact unit_descend Q s σ x (hu 1 (by decide))
  exact hu n (Nat.pos_of_ne_zero hn) σ

theorem opposite_valuation (hp : p.val = 2) (n : ℕ) :
    VExact p.val (Q.ev (s+n,τ) (r.opposite Q s τ)) (if n=0 then 1 else 1/2) := by
  obtain ⟨x,hx,hunit⟩ := r.opposite_factor Q s τ hp
  have he : ‖Q.ev (s+n,τ) (r.opposite Q s τ)‖ =
      ‖Q.ev (s+n,τ) (r.difference Q s (1-τ r.imag))‖ := by
    rw [hx,map_mul,norm_mul,hunit,mul_one]
  have hu := (r.imag_shift τ hp).2
  split
  next h =>
    subst n
    have hu' := norm_p_lt_one p ℂ_[p]
    rw [VExact,he,add_zero,r.difference_at Q _ τ _ (by nlinarith),
      show 1+τ r.imag-(1-τ r.imag)=2*τ r.imag by ring,norm_mul,r.imag_norm,mul_one,
      show (2:ℂ_[p]) = p.val by exact_mod_cast hp.symm]
    exact exact_prime p
  next h =>
    have hp' : VExact p.val ((Q.ev (s+n,τ) (r.opposite Q s τ))^2) 1 := by
      rw [VExact,norm_pow,he,r.difference_upper Q s τ hp _ hu (Nat.pos_of_ne_zero h)]
      exact exact_prime p
    simpa using hp'.of_pow (by decide : 2 ≠ 0)

#print axioms opposite_valuation
end ErdosWoods.Comparison.Orders.Radicals
