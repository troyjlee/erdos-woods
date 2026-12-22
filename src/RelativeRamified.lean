import RelativeShift
import OAI.NumberTheory.Beal.Jets.Valuation

/-!
# Unequal shifts at 2 and 3

Use 1+√3 and √3 respectively. Their squared absolute values are |p|
under both embeddings. The Frobenius error of either uniformizer at
a positive shift therefore has valuation 1/2. Since the two contact
valuations sum to 1, both must equal 1/2.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

theorem exact_prime (p : Nat.Primes) : VExact p.val (p.val:ℂ_[p]) 1 := by
  simpa only [PadicComplex.coe_eq,map_natCast] using (VExact.self (p:=p.val)).coe

theorem unit_image (σ : K →+* ℂ_[p]) {a b : 𝓞 K} (h : a*b=1) :
    ‖σ a‖ = 1 := by
  have ht : σ a * σ b = 1 := by
    rw [← map_mul]
    have e : (a:K) * (b:K) = 1 := by
      simpa only [map_mul,map_one] using congrArg (algebraMap (𝓞 K) K) h
    rw [e,map_one]
  have hn := congrArg norm ht
  rw [norm_mul,norm_one] at hn
  exact le_antisymm (Fontaine.branch_norm σ a)
    (hn ▸ mul_le_of_le_one_right (norm_nonneg _) (Fontaine.branch_norm σ b))

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)

theorem uniformizer (hp : p.val = 2 ∨ p.val = 3) :
    ∃ a : 𝓞 r.coeff, ∀ σ : r.coeff →+* ℂ_[p], ‖σ a‖^2 = ‖(p.val:ℂ_[p])‖ := by
  rcases hp with hp|hp
  · refine ⟨1+r.alpha,fun σ => ?_⟩
    have u : (2+r.alpha) * (2-r.alpha) = 1 := by
      rw [show (2+r.alpha) * (2-r.alpha) = 4-r.alpha^2 by ring, r.alpha_sq]
      norm_num
    have sq : (1+r.alpha)^2 = 2 * (2+r.alpha) := by
      linear_combination r.alpha_sq
    have eq : ((↑(1+r.alpha:𝓞 r.coeff):r.coeff))^2 = 2 * ↑(2+r.alpha:𝓞 r.coeff) := by
      simpa only [map_pow,map_mul,map_ofNat] using congrArg (algebraMap (𝓞 r.coeff) r.coeff) sq
    rw [← norm_pow,← map_pow,eq,map_mul,map_ofNat,norm_mul,unit_image σ u,mul_one]
    congr 1
    exact_mod_cast hp.symm
  refine ⟨r.alpha,fun σ => ?_⟩
  rw [← norm_pow,← map_pow,r.alpha_sq_coeff,map_ofNat]
  congr 1
  exact_mod_cast hp.symm

theorem ramified (P : Prism p K) (s n : ℕ) (e : Bool ≃ (K →+* ℂ_[p]))
    (hn : 0 < n) (a : 𝓞 K) (ha : ∀ σ : K →+* ℂ_[p], ‖σ a‖^2 = ‖(p.val:ℂ_[p])‖)
    (σ τ : K →+* ℂ_[p]) :
    VExact p.val (P.ev (s+n,τ) (P.eta (s,σ))) (1/2) := by
  have pos : 0 < ‖τ a‖ := by nlinarith [ha τ,Fontaine.normP_pos p,norm_nonneg (τ a)]
  have lt : ‖τ a‖ < 1 := by nlinarith [ha τ,norm_p_lt_one p ℂ_[p]]
  have lower (ρ : K →+* ℂ_[p]) :
      ‖τ a‖ ≤ ‖P.ev (s+n,τ) (P.eta (s,ρ))‖ := by
    have eq : ‖ρ a‖ = ‖τ a‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((ha ρ).trans (ha τ).symm)
    have hl : ‖(ρ a)^(p.val^n)‖ < ‖τ a‖ := by
      rw [norm_pow,eq]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ pos lt
        (one_lt_pow₀ p.prop.one_lt hn.ne')
    have bound := integral_bound P s n ρ τ a
    rwa [Fontaine.norm_sub_of_lt hl] at bound
  have eq : ‖P.ev (s+n,τ) (P.eta (s,σ))‖ = ‖τ a‖ := by
    have pair := pair_product P s n τ e hn
    rw [← ha τ] at pair
    obtain ⟨b,rfl⟩ := e.surjective σ
    cases b
    · refine le_antisymm ?_ (lower _)
      exact le_of_mul_le_mul_right (by
        rw [← sq,← pair]
        exact mul_le_mul_of_nonneg_left (lower _) (norm_nonneg _)) pos
    refine le_antisymm ?_ (lower _)
    apply le_of_mul_le_mul_left _ pos
    rw [← sq,← pair]
    exact mul_le_mul_of_nonneg_right (lower _) (norm_nonneg _)
  have hp : VExact p.val ((P.ev (s+n,τ) (P.eta (s,σ)))^2) 1 := by
    unfold VExact
    rw [norm_pow,eq,ha]
    exact exact_prime p
  simpa using hp.of_pow (by decide : 2 ≠ 0)

theorem small_contact (P : Prism p r.coeff) (ι : E →+* ℂ_[p]) (s n : ℕ) (b c : Bool)
    (hn : 0 < n) (hp : p.val ≤ 3) :
    VExact p.val (P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι c))) (1/2) := by
  have h := p.prop.two_le
  obtain ⟨a,ha⟩ := uniformizer (p:=p) r (by omega)
  exact ramified P s n (r.branch ι) hn a ha _ _

#print axioms small_contact
end ErdosWoods.Comparison.Orders.Relative
