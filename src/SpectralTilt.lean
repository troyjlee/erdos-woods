import SpectralGamma
import SpectralRowSum
import SelectedIntegralFrame

/-!
# Centered shifts and the exact two sums of archimedean pivots
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

open ErdosWoods.Comparison.Orders.Symmetric (q)

def tilt (a : ℝ) (i : Rows n) := (2 * (i.val:ℝ) - n) * a

theorem tilt_zero (a : ℝ) : ∑ i : Rows n, tilt n a i = 0 := by
  have h := Symmetric.reversal n 0 (2*a) (fun _ => 1) (by simp)
  simp only [mul_one,mul_zero,zero_mul] at h
  unfold tilt
  erw [Fin.sum_univ_eq_sum_range (fun i => (2*(i:ℝ)-n)*a)]
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => by rw [q];ring

theorem tilt_le (i : Rows n) {a : ℝ} (ha : 0 ≤ a) :
    |tilt n a i| ≤ n * a := by
  rw [tilt,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_right _ ha
  have hh : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

omit [IsGalois ℚ E] in
theorem frame_pivot_sum (a : ℝ) :
    ∑ i : Rows n, tilt n a i * archPivot r.z (r.archFrame v).direct n i =
      J n * a * log 2 := by
  have hh := r.archFrame_centered v n (2*a) (-(n:ℝ)*a)
  rw [Selected.centered,show (n:ℝ)*(2*a)/2 + -(n:ℝ)*a = 0 by ring,zero_mul,sub_zero] at hh
  simp only [rowPrice,r.archFrame_finite,mul_zero,finsum_zero,add_zero] at hh
  rw [show J n * a * log 2 = J n * (2*a) * (log 2/2) by ring,←hh]
  exact sum_congr rfl fun i _ => by unfold tilt;ring

omit [IsGalois ℚ E] in
theorem plain_pivot_sum : ∑ i : Rows n, archPivot r.z 1 n i = gram n := by
  have hd : (1 : Pairing E).det ≠ 0 := by simp
  have he := r.rowPrice_affine hd n 0 1
  have hf (i : Rows n) (w : FinPlace E) : finitePivot 1 n i w = 0 := by
    have h := (FlagBasis.identity (𝓞 E)).finite_free n i w
    have h1 : ((FlagBasis.identity (𝓞 E)).map (algebraMap (𝓞 E) E)).direct = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [FlagBasis.identity,FlagBasis.map,FlagBasis.direct]
    rwa [h1] at h
  simpa [gram,rowPrice,hf,neg_div] using he

#print axioms plain_pivot_sum

end ErdosWoods.Comparison.Orders.Radicals
