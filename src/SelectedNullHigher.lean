import SelectedNullProjection

/-!
# Contact columns at distinct shifts

The discounted valuation of the later Teichmüller lift dominates the
coefficient subtraction in norm at an earlier shift. The two opposite
fibres above the ramified prime can therefore be handled separately.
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

theorem unit_below (x : Q.R) (hu : ∀ σ, ‖Q.ev (s+n,σ) x‖ = 1) :
    ‖Q.ev (s,τ) x‖ = 1 := by
  induction n with
  | zero => exact hu τ
  | succ n ih => exact ih fun σ => unit_descend Q (s+n) σ x hu

theorem below_charge (hn : 0 < n) {x : ℂ_[p]} (h₀ : 0 < ‖x‖) (h₁ : ‖x‖ < 1)
    {z : Q.R} (hz : ‖Q.ev (s,τ) z‖ = ‖x‖) {a : ℝ} (hx : VExact p.val x a) :
    Q.w (s,τ) (z - Q.teich (s+n) x) = a * log p.val / (p.val:ℝ)^(s+n) := by
  have hp := Q.teich_consistent (Q.isTeich_teich (s+n) x) s n τ τ
  rw [Q.ev_teich _ _ _ h₁.le] at hp
  have hl : ‖Q.ev (s,τ) z‖ < ‖Q.ev (s,τ) (Q.teich (s+n) x)‖ := by
    rw [hz]
    by_contra! h
    have hc := pow_le_pow_left₀ (norm_nonneg _) h (p.val^n)
    rw [← norm_pow,← hp] at hc
    exact (show ‖x‖ ^ (p.val^n) < ‖x‖ by simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ h₀ h₁ (one_lt_pow₀ p.prop.one_lt hn.ne')).not_ge hc
  have he : VExact p.val (Q.ev (s+n,τ) (Q.teich (s+n) x)) a := by
    rwa [Q.ev_teich _ _ _ h₁.le]
  rw [← show Q.w (s+n,τ) (Q.teich (s+n) x) = _ from Haar.discount Q _ he,
    Q.teich_w (Q.isTeich_teich ..) (s+n,τ) (s,τ),Prism.w,Prism.w,map_sub,
    norm_sub_rev,Fontaine.norm_sub_of_lt hl]

theorem later_sum (hn : 0 < n) :
    (∑ σ, contact Q (s,τ) (s+n,σ)) = log p.val / (p.val:ℝ)^(s+n) := by
  have ne (σ : E →+* ℂ_[p]) (_ : σ ∈ univ) :
      Q.ev (s,τ) (Q.eta (s+n,σ)) ≠ 0 :=
    Q.ev_eta_ne (fun e => (show s<s+n by omega).ne (congrArg Prod.fst e))
  rw [← show Q.w (s,τ) (Q.xi (s+n)) = ∑ σ, contact Q (s,τ) (s+n,σ) by
    rw [Q.xi_eq_prod,Q.w_prod _ _ _ ne]; rfl,Q.xi_def]
  simpa using below_charge Q s n τ hn (Fontaine.normP_pos p) (norm_p_lt_one p ℂ_[p])
    (z:=p.val) (by rw [map_natCast]) (exact_prime p)

theorem later_opposite (hp : p.val = 2) (hn : 0 < n) :
    Q.w (s,τ) (r.opposite Q (s+n) τ) = 1/2 * log p.val / (p.val:ℝ)^(s+n) := by
  obtain ⟨x,hx,hu⟩ := r.opposite_factor Q (s+n) τ hp
  have h := unit_below Q s n τ x (hu 0)
  have he : Q.w (s,τ) (r.opposite Q (s+n) τ) =
      Q.w (s,τ) (r.difference Q (s+n) (1-τ r.imag)) := by
    rw [hx,Prism.w,Prism.w,map_mul,norm_mul,h,mul_one]
  obtain ⟨ha,hb⟩ := r.imag_shift τ hp
  rw [he,difference]
  have hv : VExact p.val ((1-τ r.imag)^2) 1 := by
    rw [VExact,norm_pow,hb];exact exact_prime p
  apply below_charge Q s n τ hn
  · nlinarith [Fontaine.normP_pos p,norm_nonneg (1-τ r.imag)]
  · nlinarith [norm_p_lt_one p ℂ_[p]]
  · rw [Q.ev_of]
    change ‖τ (1+r.imag)‖ = _
    rw [map_add,map_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha.trans hb.symm)
  · simpa using hv.of_pow (by decide : 2 ≠ 0)

#print axioms later_opposite
end ErdosWoods.Comparison.Orders.Radicals
