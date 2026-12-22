import SelectedNullCore
import SelectedNullMixture
import SelectedNullFixed
import SelectedBillExterior

/-!
# A truncation-independent bound on the archimedean contribution of a core test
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
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Filter
open scoped Topology
variable {I : Type} [Fintype I] {B : Null.Book I} {ε : ℝ}

open Trace
variable (z : Weight A E) {L : ℝ} {d : ℕ} (o : Null.Outer A D H N)
  (hz : TestCore A z L) (hL : L ≤ H) (hd : ∀ g i, z g i ≤ d)

def bar (D i j : ℕ) :=
  |rect directAt (1/((↑(i+1:ℕ):ℝ)/D)) (1/((i:ℝ)/D)) (1/((↑(j+1:ℕ):ℝ)/D)) (1/((j:ℝ)/D))| +
    |rect reflectAt (1/((↑(i+1:ℕ):ℝ)/D)) (1/((i:ℝ)/D)) (1/((↑(j+1:ℕ):ℝ)/D)) (1/((j:ℝ)/D))|

theorem bar_pos (D i j : ℕ) : 0 ≤ bar D i j := add_nonneg (abs_nonneg _) (abs_nonneg _)

def reserve (E : Type) [Field E] [NumberField E] (D H : ℕ) :=
  (Fintype.card Gal(E/ℚ):ℝ)^2 * ∑ i ∈ range (D*H), ∑ j ∈ range (D*H), bar D i j

include o hz hL hd

theorem row_bound (g k : Gal(E/ℚ)) :
    (∑ i, ∑ j, -(frequencyCost A (g,i) (k,j) * ((z g i:ℝ) * z k j))) ≤
      (d:ℝ)^2 * ∑ i ∈ range (D*H), ∑ j ∈ range (D*H), bar D i j := by
  rw [mul_sum]
  refine o.shrink _ (fun i => mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ => bar_pos ..))
    _ ?_ (fun i hi => by simp [hz i (hL.trans hi)])
  intro i
  rw [mul_sum]
  refine o.shrink _ (fun j => mul_nonneg (sq_nonneg _) (bar_pos ..))
    _ ?_ (fun j hj => by simp [hz j (hL.trans hj)])
  intro j
  rw [mul_comm ((d:ℝ)^2),neg_mul_eq_neg_mul]
  refine mul_le_mul ?_ ?_ (by positivity) (bar_pos ..)
  · refine (neg_le_abs _).trans ((Charges.frequency_abs A (g,i) (k,j)).trans ?_)
    simp only [bar,shell,o.left,o.right,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr o.resolution.ne' : (D:ℝ) ≠ 0), le_refl]
  · rw [sq];exact mul_le_mul (by exact_mod_cast hd g i) (by exact_mod_cast hd k j)
      (by positivity) (by positivity)

theorem gamma_bound :
    Cost.form (frequencyCost A) (Function.uncurry z) ≤ (d:ℝ)^2 * reserve E D H := by
  let B := ∑ i ∈ range (D*H), ∑ j ∈ range (D*H), bar D i j
  rw [Cost.form,Fintype.sum_prod_type]
  have he : (d:ℝ)^2 * reserve E D H = ∑ _g : Gal(E/ℚ), ∑ _k : Gal(E/ℚ), (d:ℝ)^2*B := by
    simp only [reserve,sum_const,card_univ,nsmul_eq_mul,B]; ring
  rw [he,← sum_neg_distrib]
  refine sum_le_sum fun g _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_le_sum fun k _ => ?_
  simp only [← sum_neg_distrib]
  exact row_bound A z o hz hL hd g k

#print axioms gamma_bound
end ErdosWoods.Comparison.Orders.Radicals
