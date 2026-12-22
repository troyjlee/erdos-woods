import SelectedFrame

/-!
# Heights in the split metric

The finite part is the sup metric on the actual coordinates, equivalent
to the split sup metric at the chosen bases. At infinity we use the
Euclidean norm of the two split coefficients. Finite-place truncation
and averaging over complex embeddings are exact identities.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Selected
variable {E : Type*} [Field E] [NumberField E]

def finiteLog (v : FinPlace E) (x : Fin 2 → E) : ℝ := log (v.place.abvMax x)

def archLog (z : E) (w : InfinitePlace E) (x : Fin 2 → E) : ℝ :=
  log ((w (coordinates z x 0))^2 + (w (coordinates z x 1))^2)/2

def finiteHeight (x : Fin 2 → E) : ℝ :=
  ∑ᶠ v : FinPlace E, v.place.weight * finiteLog v x

def archHeight (z : E) (x : Fin 2 → E) : ℝ :=
  ∑ w : InfinitePlace E, (Place.inf w).weight * archLog z w x

def height (z : E) (x : Fin 2 → E) : ℝ := finiteHeight x + archHeight z x

theorem finiteSupport (x : Fin 2 → E) :
    Function.HasFiniteSupport (fun v : FinPlace E => finiteLog v x) :=
  (Place.hasFiniteSupport_log_abvMax (x:=x) (Set.finite_range _)).comp_of_injective (g:=Place.fin)
    Place.fin_injective

theorem finiteTerms (x : Fin 2 → E) :
    Function.HasFiniteSupport (fun v : FinPlace E => v.place.weight * finiteLog v x) :=
  (finiteSupport x).mul_right (fun v => v.place.weight)

def support (x : Fin 2 → E) : Finset (FinPlace E) := (finiteSupport x).toFinset

theorem mem_support {x : Fin 2 → E} {v : FinPlace E} :
    v ∈ support x ↔ finiteLog v x ≠ 0 :=
  (finiteSupport x).mem_toFinset

theorem finite_truncate {x : Fin 2 → E} {A : Finset (FinPlace E)}
    (sub : support x ⊆ A) :
    finiteHeight x = ∑ v ∈ A, v.place.weight * finiteLog v x := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply sub
  exact mem_support.mpr fun eq => hv (mul_eq_zero_of_right _ eq)

theorem arch_embedding_sum (f : InfinitePlace E → ℝ) :
    (∑ w, (Place.inf w).weight * f w) =
      (∑ σ : E →+* ℂ, f (InfinitePlace.mk σ)) / Module.finrank ℚ E := by
  let F : Place E → ℝ := fun v => match v with
    | .inf w => f w
    | .fin _ => 0
  have h : Function.HasFiniteSupport
      (fun v : Place E => if v.base = none then v.weight * F v else 0) :=
    (Place.finite_base E none).subset fun v hv => of_not_not fun h => hv (ite_eq_right h)
  have eq := Emb.expect_place (K:=E) none F
  rw [Place.finsum_split h, expect_eq_sum_div_card,card_univ,Embeddings.card] at eq
  simp only [Place.base,ite_true,ite_false,Option.some_ne_none,
    finsum_zero,add_zero] at eq
  exact eq.symm

theorem arch_embeddings (z : E) (x : Fin 2 → E) :
    archHeight z x = (∑ σ : E →+* ℂ,
      log (‖σ (coordinates z x 0)‖ ^ 2 + ‖σ (coordinates z x 1)‖ ^ 2)/2) /
      Module.finrank ℚ E := by
  exact arch_embedding_sum (fun w => archLog z w x)

theorem height_truncate (z : E) {x : Fin 2 → E} {A : Finset (FinPlace E)}
    (sub : support x ⊆ A) :
    height z x = (∑ v ∈ A, v.place.weight * finiteLog v x) +
      (∑ σ : E →+* ℂ,
        log (‖σ (coordinates z x 0)‖ ^ 2 + ‖σ (coordinates z x 1)‖ ^ 2)/2) /
        Module.finrank ℚ E := by
  rw [height,finite_truncate sub,arch_embeddings]

end Selected

namespace Radicals
open Selected
variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)

theorem flag_archLog (u : InfinitePlace E) {w : E} (hw : w^12 = 1) :
    archLog r.z u (flag r.z w) = log 2/2 := by
  have h : u w = 1 := unit_abv hw (Place.inf u).abv
  rw [archLog,flag,coordinates_row r.signed_det]
  norm_num [h]

theorem flag_height {w : E} (hw : w^12 = 1) :
    height r.z (flag r.z w) = log 2/2 := by
  have hz : finiteHeight (flag r.z w) = 0 := by
    unfold finiteHeight finiteLog
    simp [r.finite_flag _ hw]
  rw [height,hz,zero_add,archHeight]
  simp_rw [r.flag_archLog _ hw]
  rw [← sum_mul,Place.sum_weight_inf,one_mul]

theorem selected_fee {q : ErdosWoods.Comparison.Four.Spectral.Ratio}
    (r : Radicals q.value E) (A : Finset ℕ) (v : FinPlace E)
    (hv : v ∈ (r.selectedFlags A).places) :
    2 * (r.selectedFlags A).weight v * height r.z (flag r.z ((r.selectedFlags A).root v)) =
      rate q v.resPrime.val * (log 2 / 6) * log v.resPrime.val := by
  rw [r.flag_height ((r.selectedFlags A).twelfth v hv)]
  change 2 * flagRate q v.resPrime.val * _ = _
  unfold flagRate
  ring

end Radicals
#print axioms Selected.height_truncate
#print axioms Radicals.selected_fee
end ErdosWoods.Comparison.Orders
