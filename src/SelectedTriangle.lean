import SelectedFibre
import OAI.NumberTheory.Beal.Jets.PrismTensor

/-!
# Interpolation in the ordered parameter basis

For a fixed shift, order the coefficient embeddings.  Successive
Teichmüller remainders give an integral triangular interpolation formula.
In particular the discriminant upper bound on the product of contacts
is attained. This argument requires no local basis of the relative
extension.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Descent
open NumberField Finset OAI.NumberTheory.Beal.Jets ErdosWoods.Comparison.Orders.Symmetric
open scoped Classical

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {f : F →+* E}

open Fontaine
variable (Q : Prism p E) (s : ℕ)

section Ordered
variable [LinearOrder (Branch p E)]

theorem expand_rows (ι : Branch p E) (S : Finset (Branch p E)) (x : Q.R) :
    ∃ c : Branch p E → Q.R, ∀ σ ∈ S, Q.ev (s,σ) x =
      ∑ τ ∈ S, Q.ev (s,σ) (∏ υ ∈ S.filter (· < τ), Q.eta (s,υ)) *
        Q.ev (s,ι) (c τ) := by
  induction S using Finset.induction_on_min generalizing x with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a S h ih =>
    have ha : a ∉ S := fun hin => lt_irrefl _ (h a hin)
    let z := Q.teich s (Q.ev (s,a) x)
    have hz (σ : Branch p E) : Q.ev (s,σ) z = Q.ev (s,a) x :=
      Q.ev_teich _ _ _ (Q.norm_ev_le_one ..)
    obtain ⟨y,hy⟩ := (Q.ker (s,a) (x-z)).mp (by rw [map_sub,hz,sub_self])
    obtain ⟨c,hc⟩ := ih y
    refine ⟨Function.update c a z, fun σ hσ => ?_⟩
    have hzero : (insert a S).filter (· < a) = ∅ := by
      ext b
      simp only [mem_filter,mem_insert,notMem_empty,iff_false]
      rintro ⟨rfl|hb,hlt⟩
      · exact lt_irrefl _ hlt
      · exact (h b hb).not_ge hlt.le
    rw [sum_insert ha,hzero,prod_empty,map_one,one_mul,Function.update_self,hz]
    have he : Q.ev (s,σ) x = Q.ev (s,a) x + Q.ev (s,σ) (Q.eta (s,a)) * Q.ev (s,σ) y := by
      rw [← map_mul, ← hy,map_sub,hz,add_sub_cancel]
    rw [he]
    congr 1
    have hp : Q.ev (s,σ) (Q.eta (s,a)) * Q.ev (s,σ) y =
        Q.ev (s,σ) (Q.eta (s,a)) * ∑ τ ∈ S,
          Q.ev (s,σ) (∏ υ ∈ S.filter (· < τ), Q.eta (s,υ)) * Q.ev (s,ι) (c τ) := by
      rcases mem_insert.mp hσ with rfl|hs
      · rw [Q.ev_eta_self,zero_mul,zero_mul]
      · rw [hc σ hs]
    rw [hp,mul_sum]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_insert,ite_eq_left (h τ hτ),prod_insert (fun hm => ha (mem_filter.mp hm).1),
      map_mul,Function.update_of_ne (h τ hτ).ne',mul_assoc]

theorem discr_factor (ι : Branch p E) :
    ‖(discr E : ℂ_[p])‖ ≤
      (∏ σ : Branch p E, ∏ τ ∈ univ.filter (· < σ), ‖Q.ev (s,σ) (Q.eta (s,τ))‖)^2 := by
  let M := Matrix.of fun σ τ : Branch p E =>
    Q.ev (s,σ) (∏ υ ∈ univ.filter (· < τ), Q.eta (s,υ))
  let B := Matrix.of fun σ τ : Branch p E => σ (arithBasis p E τ)
  choose c hc using fun τ => expand_rows Q s ι univ (Q.of (arithBasis p E τ))
  let C := Matrix.of fun υ τ => c τ υ
  have h : B = M * (Q.ev (s,ι)).mapMatrix C := by
    ext σ τ
    have hx := hc τ σ (mem_univ σ)
    rw [Q.ev_of] at hx
    rw [Matrix.mul_apply]
    exact hx
  have ht : M.BlockTriangular OrderDual.toDual := by
    intro σ τ hst
    change Q.ev (s,σ) (∏ υ ∈ univ.filter (· < τ), Q.eta (s,υ)) = 0
    rw [map_prod]
    exact prod_eq_zero (mem_filter.mpr ⟨mem_univ σ,hst⟩) (Q.ev_eta_self _)
  have hm : ‖M.det‖ = ∏ σ : Branch p E,
      ∏ τ ∈ univ.filter (· < σ), ‖Q.ev (s,σ) (Q.eta (s,τ))‖ := by
    rw [M.det_of_isLowerTriangular ht,norm_prod]
    exact prod_congr rfl fun σ _ => by rw [← norm_prod,← map_prod]; rfl
  have hb : B.det ^ 2 = (discr E : ℂ_[p]) := branch_det
  rw [← hb,h,Matrix.det_mul,← RingHom.map_det,norm_pow,norm_mul,← hm]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (Q.norm_ev_le_one ..)) _

theorem discr_log (ι : Branch p E) :
    Real.log ‖(discr E : ℂ_[p])‖ =
      2 * ∑ σ : Branch p E, ∑ τ ∈ univ.filter (· < σ),
        Real.log ‖Q.ev (s,σ) (Q.eta (s,τ))‖ := by
  apply le_antisymm _ (Q.contact_discr s)
  have hpos : 0 < ‖(discr E : ℂ_[p])‖ :=
    norm_pos_iff.mpr (Int.cast_ne_zero.mpr (discr_ne_zero E))
  have hp (σ τ : Branch p E) (h : τ ∈ univ.filter (· < σ)) :
      0 < ‖Q.ev (s,σ) (Q.eta (s,τ))‖ :=
    norm_pos_iff.mpr (Q.ev_eta_ne fun he => (mem_filter.mp h).2.ne' (congrArg Prod.snd he))
  refine le_trans (Real.log_le_log hpos (discr_factor Q s ι)) (le_of_eq ?_)
  rw [Real.log_pow,Real.log_prod (fun σ _ => (prod_pos (hp σ)).ne'),Nat.cast_ofNat]
  exact congrArg _ (sum_congr rfl (fun σ _ => Real.log_prod (fun τ h => (hp σ τ h).ne')))

end Ordered
end ErdosWoods.Comparison.Orders.Descent
