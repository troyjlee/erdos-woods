import SelectedHeight

/-!
# Independence of the vector representative

The common factor contributes its log norm at every place. These
terms cancel exactly by the product formula, so the height of a
line can be computed before or after descent to the coefficient field.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical

namespace Selected

variable {E : Type*} [Field E] {x y : Fin 2 → E} {c z : E}

theorem aligned_scalar (hx : x ≠ 0) (hy : y ≠ 0) (h : aligned x y) :
    ∃ c : E, c ≠ 0 ∧ y = fun i => c * x i := by
  unfold aligned at h
  have coord (a : Fin 2 → E) (ha : a ≠ 0) (hz : a 0 = 0) : a 1 ≠ 0 := by
    intro he
    apply ha
    funext i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> assumption
  by_cases ex : x 0 = 0
  · have hx' := coord x hx ex
    have ey : y 0 = 0 := (mul_eq_zero.mp (h.symm.trans (mul_eq_zero_of_left ex _))).resolve_left hx'
    have hy' := coord y hy ey
    refine ⟨y 1/x 1,div_ne_zero hy' hx',?_⟩
    funext i
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [ex,ey,hx']
  have ey : y 0 ≠ 0 := by
    intro yz
    apply mul_ne_zero ex (coord y hy yz)
    exact h.trans (mul_eq_zero_of_right _ yz)
  refine ⟨y 0/x 0,div_ne_zero ey ex,?_⟩
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [div_mul_cancel₀ _ ex]
  rw [div_mul_eq_mul_div,eq_div_iff ex,mul_comm,mul_comm (y 0)]
  exact h

variable [NumberField E]

theorem finiteLog_scale (v : FinPlace E) (hx : x ≠ 0) (hc : c ≠ 0) :
    finiteLog v (fun i => c*x i) = log (v.abv c) + finiteLog v x := by
  have eq : v.place.abvMax (fun i => c*x i) = v.abv c * v.place.abvMax x := by
    rw [sup_two,sup_two,map_mul,map_mul,mul_max_of_nonneg _ _ (v.abv.nonneg c)]
  rw [finiteLog,eq,log_mul (v.abv.pos hc).ne'
    (v.place.abvMax_pos (Set.finite_range x) hx).ne',finiteLog]

theorem arch_sq_pos (w : InfinitePlace E) (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) :
    0 < (w (coordinates z x 0))^2 + (w (coordinates z x 1))^2 := by
  by_cases h₀ : coordinates z x 0 = 0
  · have h₁ : coordinates z x 1 ≠ 0 := by
      intro e
      apply hx
      have hh := row_coordinates hz x
      rw [e,h₀] at hh
      rw [← hh]
      ext i
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [row]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos ((Place.inf w).abv.pos h₁) _)
  exact add_pos_of_pos_of_nonneg (pow_pos ((Place.inf w).abv.pos h₀) _) (sq_nonneg _)

theorem archLog_scale (w : InfinitePlace E) (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) (hc : c ≠ 0) :
    archLog z w (fun i => c*x i) = log (w c) + archLog z w x := by
  have hp : 0 < w c := (Place.inf w).abv.pos hc
  rw [archLog,archLog,coordinates_scale,map_mul,map_mul,mul_pow,mul_pow,← mul_add,
    log_mul (pow_pos hp _).ne' (arch_sq_pos w hz hx).ne',log_pow]
  push_cast
  ring

theorem scalar_support (c : E) :
    Function.HasFiniteSupport (fun v : Place E => v.weight * log (v.abv c)) :=
  (Place.hasFiniteSupport_log c).mul_right _

theorem height_scale (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) (hc : c ≠ 0) :
    height z (fun i => c*x i) = height z x := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * log (v.abv c)) :=
    (scalar_support c).comp_of_injective (g:=Place.fin) Place.fin_injective
  have pf := Place.product_formula c
  rw [Place.finsum_split (scalar_support c)] at pf
  change (∑ w : InfinitePlace E, (Place.inf w).weight * log (w c)) +
    (∑ᶠ v : FinPlace E, v.place.weight * log (v.abv c)) = 0 at pf
  unfold height finiteHeight archHeight
  simp_rw [finiteLog_scale _ hx hc,archLog_scale _ hz hx hc,mul_add]
  rw [finsum_add_distrib hf (finiteTerms x),sum_add_distrib]
  linarith only [pf]

theorem height_aligned (hz : z⁻¹-z ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : aligned x y) : height z y = height z x := by
  obtain ⟨_,hc,rfl⟩ := aligned_scalar hx hy h
  exact height_scale hz hx hc

end Selected
namespace Radicals
open Selected
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    (r : Radicals t E)

theorem flag_height_descent (w : E) (hw : w^12 = 1) :
    ∃ b : Fin 2 → r.coeff, b ≠ 0 ∧ aligned (flag r.z w) (fun i => (b i:E)) ∧
      height r.z (fun i => (b i:E)) = log 2/2 := by
  obtain ⟨b,hb,ha⟩ := r.flag_descent w hw
  have hb' : (fun i => (b i:E)) ≠ 0 := by
    intro he
    apply hb
    funext i
    exact Subtype.ext (congrFun he i)
  refine ⟨b,hb,ha,?_⟩
  exact (height_aligned r.signed_det (r.nonzero w 1 (Or.inr one_ne_zero)) hb' ha).trans
    (r.flag_height hw)

end Radicals
#print axioms Radicals.flag_height_descent
end ErdosWoods.Comparison.Orders
