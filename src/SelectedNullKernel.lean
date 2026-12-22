import SelectedNullEmbeddings
import SpectralCompatible

/-!
# The actual archimedean cost matrix for the filtration

The matrix carries a minus sign to match Filtration.Cost.form. Different
entries on the same hand are independent unless they have identical
Galois labels. Conjugate entries lie in the same real column.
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

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
open ErdosWoods.Comparison.Four.Spectral (Ratio)

def atCost (c : Gal(E/ℚ)) (x y : Board E A) :=
  -((if y.1 = x.1 then shell A directAt x.2 y.2 else 0) +
    (if y.1 = c*x.1 then shell A reflectAt x.2 y.2 else 0))

def frequencyCost (x y : Board E A) :=
  (∑ σ : E →+* ℂ, atCost A (starAuto σ) x y) / Module.finrank ℚ E

omit [IsGalois ℚ E] in
theorem atCost_form (c : Gal(E/ℚ)) (a : Weight A E) :
    Cost.form (atCost A c) (Function.uncurry a) = boardGamma A c a := by
  have he (g : Gal(E/ℚ)) (I J : A.Piece) :
      -(∑ h, atCost A c (g,I) (h,J) * ((a g I:ℝ)*a h J)) =
        (a g I:ℝ) * a g J * shell A directAt I J +
          (a g I:ℝ) * a (c*g) J * shell A reflectAt I J := by
    simp only [atCost,neg_mul,add_mul,ite_mul,zero_mul,sum_neg_distrib,
      sum_add_distrib,sum_ite_eq',mem_univ,ite_true,neg_neg]
    ring
  rw [Cost.form,Fintype.sum_prod_type,sum_comm,← sum_neg_distrib,boardGamma]
  refine sum_congr rfl fun I _ => ?_
  have h₁ (g : Gal(E/ℚ)) :
      (∑ y, atCost A c (g,I) y *
        (((Function.uncurry a (g,I):ℕ):ℝ)*(Function.uncurry a y:ℕ))) =
        ∑ J, ∑ h, atCost A c (g,I) (h,J) * ((a g I:ℝ)*a h J) := by
    rw [Fintype.sum_prod_type,sum_comm];rfl
  simp_rw [h₁]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_neg_distrib]
  simp only [he,sum_add_distrib,sum_mul]

theorem frequency_form (a : Weight A E) :
    Cost.form (frequencyCost A) (Function.uncurry a) = meanGamma A a := by
  simp only [meanGamma,← atCost_form,Cost.form,frequencyCost,div_mul_eq_mul_div,
    sum_mul,← sum_div,sum_neg_distrib]
  rw [sum_comm (γ:=E →+* ℂ)]
  simp_rw [sum_comm (γ:=E →+* ℂ)]
  rw [neg_div]

theorem frequency_support (x y : Board E A) (hne : frequencyCost A x y ≠ 0) :
    y.1 = x.1 ∨ ∃ σ : E →+* ℂ, y.1 = starAuto σ * x.1 := by
  by_contra! h
  exact hne (by simp [frequencyCost,atCost,h.1,h.2])

theorem frequency_relevant {q : Ratio} (R : Radicals q.value E) :
    R.Relevant A (frequencyCost A) where
  column x y h := by
    rcases frequency_support A x y h with he|⟨σ,he⟩
    · rw [he]
    rw [he,R.preserved _ _ σ (starAuto_apply σ)]
  same x y h hxy := by
    rcases frequency_support A x y h with he|⟨σ,he⟩
    · exact he.symm
    change R.shade x.1 = R.shade y.1 at hxy
    rw [he,R.swapped _ _ σ (starAuto_apply σ)] at hxy
    exact (Bool.not_ne_self _ hxy.symm).elim

#print axioms frequency_form
#print axioms frequency_relevant
end ErdosWoods.Comparison.Orders.Radicals
