import SelectedTriangle
import SelectedHomogeneous

/-!
# Absolute different in discriminant units

The normalized value is the same at every lift. The ordered triangular
formula and its reverse count each unordered contact once, so that the
sum of these values over all embeddings is the discriminant valuation.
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
variable (Q : Prism p E)

theorem contact_discr (ι : E →+* ℂ_[p]) (s : ℕ) :
    ∑ σ, -Real.log ‖Q.ev (s,σ) (Q.coeta (s,σ))‖ =
      -Real.log ‖(discr E : ℂ_[p])‖ := by
  let : LinearOrder (Branch p E) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let C := fun σ τ : Branch p E => -Real.log ‖Q.ev (s,σ) (Q.eta (s,τ))‖
  have hp : 0 < (p.val:ℝ)^s := pow_pos (by exact_mod_cast p.prop.pos) _
  have h (σ : Branch p E) : ∑ τ, C σ τ = -Real.log ‖Q.ev (s,σ) (Q.coeta (s,σ))‖ := by
    have hh := contact_sum Q (s,σ)
    change ∑ τ, C σ τ / (p.val:ℝ)^s =
      -Real.log ‖Q.ev (s,σ) (Q.coeta (s,σ))‖ / (p.val:ℝ)^s at hh
    rw [← sum_div] at hh
    exact (div_left_inj' hp.ne').mp hh
  have hsymm (σ τ : Branch p E) : C σ τ = C τ σ :=
    (div_left_inj' hp.ne').mp (contact_comm Q (s,σ) (s,τ))
  let A := fun σ τ : Branch p E => if τ < σ then C σ τ else 0
  have hsplit (σ τ : Branch p E) : C σ τ = A σ τ + A τ σ := by
    rcases lt_trichotomy σ τ with h|h|h
    · simp [A,h,h.not_gt,hsymm σ τ]
    · subst τ
      simp [A,C]
    · simp [A,h,h.not_gt]
  have hs : ∑ σ, ∑ τ, C σ τ = 2 * ∑ σ, ∑ τ, A σ τ := by
    simp_rw [hsplit,sum_add_distrib]
    rw [two_mul, sum_comm (f:=fun σ τ => A τ σ)]
  simp_rw [← h]
  rw [hs,discr_log Q s ι,← mul_neg]
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_neg_distrib, sum_filter]

def different (p : Nat.Primes) (E : Type) [Field E] [NumberField E] : ℝ :=
  -Real.log ‖(discr E : ℂ_[p])‖ / Module.finrank ℚ E

theorem different_nonneg (p : Nat.Primes) (E : Type) [Field E] [NumberField E] :
    0 ≤ different p E := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _))

variable {Q}
theorem Homogeneous.coeta_log [IsGalois ℚ E] (h : Homogeneous Q) (i : Slot p E) :
    -Real.log ‖Q.ev i (Q.coeta i)‖ = different p E := by
  have a := contact_discr Q i.2 i.1
  have hp : 0 < Module.finrank ℚ E := Module.finrank_pos
  simp_rw [fun σ => h.coeta_eq (i.1,σ) i] at a
  rw [sum_const,card_univ,NumberField.Embeddings.card,nsmul_eq_mul] at a
  exact (eq_div_iff (by exact_mod_cast hp.ne')).mpr ((mul_comm ..).trans a)

theorem Homogeneous.coeta [IsGalois ℚ E] (h : Homogeneous Q) (i : Slot p E) :
    Q.w i (Q.coeta i) = different p E / (p.val:ℝ) ^ i.1 := by
  rw [Prism.w,h.coeta_log]

end ErdosWoods.Comparison.Orders.Descent
