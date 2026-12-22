import SelectedBillRates

/-!
# Archimedean sums over the actual marked Galois classes
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Charges
open Trace Haar


def test (u : ℝ) (x y : Board E F) :=
  (if r.cls F x = r.cls F y then -u else 1) *
    ((F.main (r.cellLabel F x.1 x.2):ℝ) * F.main (r.cellLabel F y.1 y.2))

variable [IsGalois ℚ E]

theorem one_row (σ : E →+* ℂ) (u : ℝ) (g : Gal(E/ℚ)) (i j : F.Piece) :
    (∑ h, atCost F (starAuto σ) (g,i) (h,j) * test r F u (g,i) (h,j)) =
      Charges.link F (r.col g) u i j := by
  have he : g ≠ starAuto σ*g := by
    intro h
    have hs := r.swapped g (starAuto σ) σ (starAuto_apply σ)
    rw [← h] at hs
    exact (Bool.not_ne_self _ hs.symm)
  simp only [atCost,neg_mul,add_mul,ite_mul,zero_mul,sum_neg_distrib,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  simp only [test,cls,cellLabel,Prod.mk.injEq,r.preserved _ _ σ (starAuto_apply σ),he,
    true_and,false_and,ite_false,link]
  split <;> ring

theorem one_embedding (σ : E →+* ℂ) (u : ℝ) :
    Schedule.eval (atCost F (starAuto σ)) (test r F u) =
      r.lifts.degree * ∑ b, listCost s b u := by
  rw [Schedule.eval,Fintype.sum_prod_type,← r.lifts.sum]
  refine sum_congr rfl fun g _ => ?_
  change _ = listCost s (r.col g) u
  rw [← column_total F]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun j _ => one_row r F σ u g i j

theorem aggregate (u : ℝ) :
    Schedule.eval (frequencyCost F) (test r F u) =
      r.lifts.degree * ∑ b, listCost s b u := by
  have he : Schedule.eval (frequencyCost F) (test r F u) =
      (∑ σ : E →+* ℂ, Schedule.eval (atCost F (starAuto σ)) (test r F u)) /
        Module.finrank ℚ E := by
    simp only [Schedule.eval,frequencyCost,div_mul_eq_mul_div,sum_mul,← sum_div]
    rw [sum_comm (γ:=E →+* ℂ)]
    simp_rw [sum_comm (γ:=E →+* ℂ)]
  rw [he]
  simp only [one_embedding,sum_const,card_univ,nsmul_eq_mul,Embeddings.card]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')

def mixedFee (s : Size) := ∑ b, listCost s b 0

theorem signed (V : Settings A t m K d Z C) :
    (V.schedule r F).signed (frequencyCost F) =
      2 * (r.lifts.degree * Infinity.total s) := by
  have he : (V.schedule r F).signedPair = test r F 1 := by
    funext x y
    simp only [Schedule.signedPair,Schedule.weightPair,Schedule.weight,Settings.schedule,
      test,ite_mul,neg_mul,one_mul]
    by_cases he : r.cls F x = r.cls F y <;> simp only [he,↓reduceIte]
  rw [Schedule.signed,he,aggregate]
  simp only [list_fee,Fintype.sum_bool,Infinity.total]
  change _ * (2*Infinity.fee (column s 5) + 2*Infinity.fee (column s 1)) = _
  ring

theorem mixed (V : Settings A t m K d Z C) :
    (V.schedule r F).mixed (frequencyCost F) =
      r.lifts.degree * mixedFee s := by
  rw [← show Schedule.eval (frequencyCost F) (test r F 0) =
    r.lifts.degree * mixedFee s from aggregate r F 0]
  rw [Schedule.mixed]
  congr 1
  funext x y
  simp only [Schedule.weightPair,Schedule.weight,Settings.schedule,
    test,ite_mul,neg_zero,zero_mul,one_mul]
  by_cases he : r.cls F x = r.cls F y <;> simp only [he,↓reduceIte]

#print axioms signed
#print axioms mixed
end Charges
end ErdosWoods.Comparison.Orders.Radicals
