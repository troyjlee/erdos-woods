import SelectedPrisms
import OrdersContacts

/-!
# Factoring a parameter under extension of the coefficient field

For a fixed relative branch the product of all absolute parameters over it
divides the mapped parameter. The global product over all branches is
exactly the image of ξ, a regular element, so all quotients are units.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

def fibre (f : F →+* E) (σ : F →+* ℂ_[p]) : Finset (E →+* ℂ_[p]) :=
  univ.filter fun τ => τ.comp f = σ

omit [NumberField F] in
@[simp] theorem mem_fibre {σ : F →+* ℂ_[p]} {τ : E →+* ℂ_[p]} :
    τ ∈ fibre f σ ↔ τ.comp f = σ := by simp [fibre]

theorem norm_ev_unit (Q : Prism p E) (i : Slot p E) (u : Q.Rˣ) :
    ‖Q.ev i u‖ = 1 := by
  apply le_antisymm (Q.norm_ev_le_one ..)
  have h := mul_le_mul_of_nonneg_left (Q.norm_ev_le_one i (↑u⁻¹ : Q.R))
    (norm_nonneg (Q.ev i (u : Q.R)))
  simpa only [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one, mul_one] using h

theorem w_mul_unit (Q : Prism p E) (i : Slot p E) (x : Q.R) (u : Q.Rˣ) :
    Q.w i (x*u) = Q.w i x := by
  rw [Prism.w, Prism.w, map_mul, norm_mul, norm_ev_unit, mul_one]

/-- Successive cancellation takes place after evaluation, so we need no
assumption that the tensor product is a domain. -/
theorem fibre_divides (Q : Prism p E) (t : ℕ) (x : Q.R)
    (S : Finset (E →+* ℂ_[p])) (hx : ∀ τ ∈ S, Q.ev (t,τ) x = 0) :
    ∏ τ ∈ S, Q.eta (t,τ) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert τ S hτ ih =>
    obtain ⟨y,hy⟩ := ih fun σ hσ => hx σ (mem_insert_of_mem hσ)
    have hn : Q.ev (t,τ) (∏ σ ∈ S, Q.eta (t,σ)) ≠ 0 := by
      rw [map_prod, prod_ne_zero_iff]
      exact fun σ hσ => Q.ev_eta_ne fun h => hτ ((show σ = τ from (congrArg Prod.snd h).symm) ▸ hσ)
    have h := hx τ (mem_insert_self ..)
    rw [hy, map_mul] at h
    obtain ⟨z,hz⟩ := (Q.ker (t,τ) y).mp ((mul_eq_zero.mp h).resolve_left hn)
    exact ⟨z,by rw [hy,hz,prod_insert hτ,mul_left_comm,mul_assoc]⟩

variable {s t : ℕ}

theorem ShiftMap.eta (m : ShiftMap f P Q s t) (σ : F →+* ℂ_[p]) :
    ∃ u : Q.Rˣ, m.map (P.eta (s,σ)) = (∏ τ ∈ fibre f σ, Q.eta (t,τ)) * u := by
  have h (σ : F →+* ℂ_[p]) :
      ∏ τ ∈ fibre f σ, Q.eta (t,τ) ∣ m.map (P.eta (s,σ)) := by
    apply fibre_divides
    intro τ hτ
    rw [m.ev,mem_fibre.mp hτ,P.ev_eta_self]
  choose d hd using h
  have prod_eq : ∏ σ, d σ = 1 := by
    apply (isRegular_iff_mem_nonZeroDivisors.mpr (Q.xi_regular t)).left
    have hprod := m.xi
    rw [P.xi_eq_prod, map_prod, prod_congr rfl (fun σ _ => hd σ), prod_mul_distrib] at hprod
    have hb : ∏ σ, ∏ τ ∈ fibre f σ, Q.eta (t,τ) = Q.xi t :=
      (prod_fiberwise (univ : Finset (E →+* ℂ_[p])) (fun τ => τ.comp f) (fun τ => Q.eta (t,τ))).trans
        (Q.xi_eq_prod t).symm
    rw [hb] at hprod
    exact hprod.trans (mul_one _).symm
  have hu : IsUnit (d σ) := isUnit_iff_dvd_one.mpr (prod_eq ▸ dvd_prod_of_mem d (mem_univ σ))
  exact ⟨hu.unit,hd σ⟩

end ErdosWoods.Comparison.Orders.Descent
