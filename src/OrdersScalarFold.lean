import OrdersScalarReading
import SpectralArea
import SpectralDeterminant
import SelectedNullMoments

/-! # Exact lengths and weighted prefix totals of the global board -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral (Size)
open Selected Discount Haar
open ErdosWoods.Comparison.Orders.Symmetric (interaction)
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    (v : FinPlace E) {s : Size} (A : Layout s) {C : Finset ℝ}
    (Y : Division (base v.resPrime) C) (f : Weight A E)


theorem ordinary_hits {u : ℝ} (hu : 1 ≤ u) (f : A.Piece → ℝ) (p : Nat.Primes) :
    (∑ I : A.Piece, ∑ _i ∈ A.hits p u I, f I) = A.ordinary f p u := by
  simp only [Layout.hits,sum_filter]
  rw [sum_comm,Layout.ordinary]
  refine sum_congr rfl fun i hi => ?_
  rw [A.step_hits f hu]
  simp only [Layout.hits,mem_filter,hi,true_and]

omit [IsGalois ℚ E] in
theorem ordinary_exact (w : A.Piece → ℝ) (sub : A.panelCuts v.resPrime ⊆ C) :
    (∑ D ∈ Y.parts, A.ordinary w v.resPrime (sample D) * D.len) = A.logarithmic w := by
  have hp := Y.total (f:=fun u => A.ordinary w v.resPrime u * u)
    (fun D => A.ordinary w v.resPrime (sample D) * D.len) fun D hD =>
      ((Total.linear D).scale _).onPanel (by
        intro z hz
        have h := A.step_const (Y.clean D hD) sub (sample_mem D) hz
          (one_sample v Y hD) (Y.under D hD hz).1 w
        simp only [Layout.ordinary,h])
  exact hp.value.symm.trans (A.ordinary_total w _).value

theorem price_length (sub : A.panelCuts v.resPrime ⊆ C) :
    (∑ D ∈ Y.parts, ((enumerate v A f (sample D)).length:ℝ) * D.len) =
      boardLength A f := by
  simp only [enumerate_length, sum_mul]
  rw [sum_comm,boardLength]
  refine sum_congr rfl fun g _ => ?_
  rw [← ordinary_exact v A Y _ sub]
  exact sum_congr rfl fun D hD => by
    simp only [←sum_mul,ordinary_hits A (one_sample v Y hD)]

theorem price_fee (sub : A.panelCuts v.resPrime ⊆ C) (w : ℝ) :
    (∑ D ∈ Y.parts, D.width * Jet.Scalar.fee v.resPrime
      (enumerate v A f (sample D)) w) = w * boardMass A f := by
  unfold Jet.Scalar.fee
  simp only [enumerate_sum,mul_sum]
  rw [sum_comm,boardMass,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← A.estimate_periodic _ _ Y sub,Division.estimate,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  rw [← periodic_hits A (one_sample v Y hD)]
  simp only [mul_sum]
  refine sum_congr rfl fun I _ => sum_congr rfl fun i hi => ?_
  change D.width * (f g I * (w / (v.resPrime.val:ℝ)^i)) =
    w * (D.width * (f g I / (v.resPrime.val:ℝ)^i))
  ring

#print axioms price_length
#print axioms price_fee
end ErdosWoods.Comparison.Orders.Radicals
