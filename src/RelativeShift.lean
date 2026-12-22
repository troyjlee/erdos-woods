import SelectedBranches
import OAI.NumberTheory.Beal.Jets.PrismConstruction

/-!
# Contacts at arbitrary positive Frobenius shifts

The product of the contact parameters on the lower floor is ξ. Its
absolute value at any higher floor is |p|. An individual parameter
also controls the Frobenius error of every integral input, by division
by the kernel generator of the lower evaluation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable (P : Prism p K) (s n : ℕ) (σ τ : K →+* ℂ_[p])

theorem norm_parameter (hn : 0 < n) :
    ‖P.ev (s+n,τ) (P.xi s)‖ = ‖(p.val:ℂ_[p])‖ := by
  rw [P.xi_def,map_sub,map_natCast,P.teich_consistent (P.isTeich_teich ..) s n τ τ,
    P.ev_teich s τ _ (norm_p_lt_one _ _).le]
  exact Fontaine.norm_sub_of_lt (Fontaine.normP_pow_lt (one_lt_pow₀ p.prop.one_lt hn.ne'))

theorem kernel_bound (i j : Slot p K) {x : P.R} (h : P.ev i x = 0) :
    ‖P.ev j x‖ ≤ ‖P.ev j (P.eta i)‖ := by
  obtain ⟨y,rfl⟩ := (P.ker i x).mp h
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

theorem frobenius_bound (x : P.R) :
    ‖P.ev (s+n,τ) x - (P.ev (s,σ) x)^(p.val^n)‖ ≤
      ‖P.ev (s+n,τ) (P.eta (s,σ))‖ := by
  let u := P.teich s (P.ev (s,σ) x)
  have hs : P.ev (s,σ) u = P.ev (s,σ) x :=
    P.ev_teich s σ _ (P.norm_ev_le_one ..)
  have hh : P.ev (s+n,τ) u = (P.ev (s,σ) x)^(p.val^n) := by
    rw [P.teich_consistent (show P.isTeich u from P.isTeich_teich ..) s n σ τ,hs]
  rw [← hh,← map_sub]
  exact kernel_bound P _ _ (by rw [map_sub,hs,sub_self])

theorem integral_bound (x : 𝓞 K) :
    ‖τ x - (σ x)^(p.val^n)‖ ≤ ‖P.ev (s+n,τ) (P.eta (s,σ))‖ := by
  simpa only [P.ev_of] using frobenius_bound P s n σ τ (P.of x)

theorem pair_product (e : Bool ≃ (K →+* ℂ_[p])) (hn : 0 < n) :
    ‖P.ev (s+n,τ) (P.eta (s,e false))‖ * ‖P.ev (s+n,τ) (P.eta (s,e true))‖ =
      ‖(p.val:ℂ_[p])‖ := by
  have h := norm_parameter P s n τ hn
  rw [P.xi_eq_prod,← Equiv.prod_comp e (fun b => P.eta (s,b)),Fintype.prod_bool,
    map_mul,norm_mul,mul_comm] at h
  exact h

#print axioms pair_product
#print axioms frobenius_bound
end ErdosWoods.Comparison.Orders.Relative
