import SelectedBranches
import LocalPositive
import OAI.NumberTheory.Beal.Jets.Prism

/-!
# Exact cost of the conjugate local parameter

There are just two coefficient branches. The discriminant controls the
only off-diagonal contact from above in absolute value. Evaluation of
the integral generator after subtracting its Teichmüller value at the
conjugate branch gives the converse inequality, including at 2 and 3.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open scoped Classical

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E)
  {p : Nat.Primes} (P : Prism p r.coeff) (s : ℕ)
  {σ τ : r.coeff →+* ℂ_[p]}

theorem branch_pair (h : σ ≠ τ) : univ = ({σ,τ} : Finset (r.coeff →+* ℂ_[p])) := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,NumberField.Embeddings.card,r.rank]
  simp [h]

theorem eta_discr_le (h : σ ≠ τ) :
    2 * Real.log ‖P.ev (s,σ) (P.eta (s,τ))‖ ≤ Real.log ‖(12 : ℂ_[p])‖ := by
  let f := fun μ : r.coeff →+* ℂ_[p] => decide (μ = σ)
  have all (μ : r.coeff →+* ℂ_[p]) : μ = σ ∨ μ = τ := by
    simpa [r.branch_pair h] using (mem_univ μ)
  have inj : Function.Injective f := by
    intro x y he
    rcases all x with rfl|rfl <;> rcases all y with rfl|rfl <;> simp_all [f]
  let _ : LinearOrder (r.coeff →+* ℂ_[p]) := LinearOrder.lift' f inj
  have lt : τ < σ := by
    change f τ < f σ
    simp [f,h.symm]
  have c := P.contact_discr s
  rw [r.coeff_discr] at c
  simpa [r.branch_pair h, h, lt, not_lt.mpr lt.le, filter_insert,filter_singleton] using c

theorem eta_discr_ge (h : σ ≠ τ) :
    ‖(2 : ℂ_[p]) * σ r.alpha‖ ≤ ‖P.ev (s,σ) (P.eta (s,τ))‖ := by
  have hu : ‖τ r.alpha‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (s,τ) (P.of r.alpha)
  obtain ⟨z,hz⟩ := (P.ker (s,τ) (P.of r.alpha - P.teich s (τ r.alpha))).mp
    (by rw [map_sub,P.ev_of,P.ev_teich _ _ _ hu]; exact sub_self _)
  have eq := congrArg (P.ev (s,σ)) hz
  rw [map_sub,P.ev_of,P.ev_teich _ _ _ hu,map_mul] at eq
  change σ r.alpha - τ r.alpha = _ at eq
  rw [r.coeff_opposite h.symm, sub_neg_eq_add,← two_mul] at eq
  rw [eq,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one _ _)

theorem alpha_double_sq (σ : r.coeff →+* ℂ_[p]) :
    (2 * σ r.alpha)^2 = 12 := by
  rw [mul_pow,← map_pow σ,r.alpha_sq_coeff,map_ofNat]
  norm_num

theorem eta_contact (h : σ ≠ τ) :
    ‖P.ev (s,σ) (P.eta (s,τ))‖ = ‖(2 : ℂ_[p]) * σ r.alpha‖ := by
  refine le_antisymm ?_ (r.eta_discr_ge P s h)
  have nz : 2 * σ r.alpha ≠ 0 := by
    intro he
    have e := r.alpha_double_sq σ
    rw [he] at e
    norm_num at e
  have ne : P.ev (s,σ) (P.eta (s,τ)) ≠ 0 :=
    P.ev_eta_ne (by simp [h])
  apply (Real.log_le_log_iff (norm_pos_iff.mpr ne) (norm_pos_iff.mpr nz)).mp
  have hd := r.eta_discr_le P s h
  rw [← r.alpha_double_sq σ,norm_pow,Real.log_pow] at hd
  norm_num at hd
  simpa [norm_mul] using hd

theorem eta_exact (h : σ ≠ τ) :
    VExact p.val (P.ev (s,σ) (P.eta (s,τ))) (Local.delta p.val) := by
  rw [VExact,r.eta_contact P s h]
  have h12 : VExact p.val ((2 * σ r.alpha)^2) (padicValNat p.val 12) := by
    rw [r.alpha_double_sq σ]
    simpa only [PadicComplex.coe_eq,map_natCast,map_ofNat,Nat.cast_ofNat] using (VExact.natCast (p:=p.val) (show 12 ≠ 0 by decide)).coe
  have d : (padicValNat p.val 12:ℝ) / (2:ℕ) = Local.delta p.val := by
    rw [Local.twelve,Local.delta]
    split_ifs <;> norm_num
  rw [← d]
  exact h12.of_pow (by decide)

theorem coeta_exact (i : Slot p r.coeff) :
    VExact p.val (P.ev i (P.coeta i)) (Local.delta p.val) := by
  obtain ⟨s,σ⟩ := i
  obtain ⟨τ,ne⟩ : ∃ τ : r.coeff →+* ℂ_[p], σ ≠ τ := by
    have non : Nontrivial (r.coeff →+* ℂ_[p]) := by
      rw [← Fintype.one_lt_card_iff_nontrivial,NumberField.Embeddings.card,r.rank]
      decide
    obtain ⟨τ,h⟩ := exists_ne σ
    exact ⟨τ,h.symm⟩
  simpa [Prism.coeta,r.branch_pair ne,ne,ne.symm] using r.eta_exact P s ne

theorem coeta_log (i : Slot p r.coeff) :
    -Real.log ‖P.ev i (P.coeta i)‖ = Local.delta p.val * Real.log p.val := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  rw [r.coeta_exact P i,Real.log_rpow hp,neg_mul,neg_neg]

#print axioms eta_contact
#print axioms coeta_log
end ErdosWoods.Comparison.Orders.Radicals
