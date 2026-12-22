import SelectedNullPocket

/-!
# A single quadratic error bound for all truncations on a fixed mesh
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

omit [IsGalois ℚ E] in
theorem weighted_width (f : Weight A E) (u : ℕ → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ g i, u (f g i) ≤ R) :
    (∑ g, A.average (fun i => u (f g i))) ≤ R * Fintype.card Gal(E/ℚ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (width_board (E:=E) A) hr)
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [Layout.average,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h g i) i.val.width_pos.le

include o hz hL hd

omit [IsGalois ℚ E] in
theorem length_bound :
    boardLength A z ≤ (Fintype.card Gal(E/ℚ):ℝ) * (D*H*d:ℕ) := by
  rw [boardLength]
  have h (g : Gal(E/ℚ)) : A.logarithmic (fun i => (z g i:ℝ)) ≤ ∑ _i ∈ range (D*H), (d:ℝ) := by
    refine o.shrink _ (fun _ => by positivity) _ ?_
      (fun i hi => by simp [hz i (hL.trans hi)])
    intro i
    have hl : i.val.hi ≤ 2*i.val.lo := le_of_not_gt fun he => lt_irrefl _
      (o.narrow i _ i.val.lo_mem _ ⟨by linarith [i.val.pos],he⟩)
    have hle : i.val.len ≤ 1 := by
      have hp := div_pos i.val.hi_pos i.val.pos
      refine (Real.log_le_sub_one_of_pos hp).trans ?_
      linarith [(div_le_iff₀ i.val.pos).mpr hl]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hle).trans (by exact_mod_cast hd g i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,card_range,Nat.cast_mul] using
    sum_le_sum (s:=univ) (fun g _ => h g)


def cushion (E : Type) [Field E] [NumberField E] (D H : ℕ) :=
  reserve E D H + fullDifferent E / 2 * Fintype.card Gal(E/ℚ) + Fintype.card Gal(E/ℚ) * (D:ℝ) * H

omit o hz hL hd in
theorem cushion_pos (E : Type) [Field E] [NumberField E] (D H : ℕ) :
    0 ≤ cushion E D H := by
  have hr : 0 ≤ reserve E D H :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ => bar_pos ..)
  have hf : 0 ≤ fullDifferent E := different_positive _ _
  unfold cushion; positivity

theorem core_price :
    frequencyEnergy A S Q Y z ≤ cushion E D H * (d:ℝ)^2 := by
  have hp := gamma_bound A z o hz hL hd
  have ha : 0 ≤ boardSquare A z :=
    sum_nonneg fun g _ => sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) i.val.width_pos.le
  have hs : boardSquare A z ≤ (d:ℝ)^2 * Fintype.card Gal(E/ℚ) :=
    weighted_width A z (fun n => (n:ℝ)^2) (sq_nonneg _)
      (fun g i => by exact_mod_cast Nat.pow_le_pow_left (hd g i) 2)
  have hD := mul_le_mul (div_le_div_of_nonneg_right (different_upper S) (by norm_num : (0:ℝ)≤2)) hs ha
    (div_nonneg (show 0 ≤ fullDifferent E from different_positive _ _) (by norm_num))
  have hm : boardMass A z ≤ (d:ℝ) * Fintype.card Gal(E/ℚ) :=
    weighted_width A z (fun n => (n:ℝ)) (Nat.cast_nonneg _) (fun g i => by exact_mod_cast hd g i)
  have hl : 0 ≤ boardMass A z :=
    sum_nonneg fun g _ => sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) i.val.width_pos.le
  have hg : (Fintype.card Gal(E/ℚ):ℝ) ≠ 0 := by positivity
  have hu : boardLength A z * boardMass A z / Fintype.card Gal(E/ℚ) ≤
      Fintype.card Gal(E/ℚ)*(D:ℝ)*H*(d:ℝ)^2 := by
    refine (div_le_div_of_nonneg_right (mul_le_mul (length_bound A z o hz hL hd)
      hm hl (by positivity)) (Nat.cast_nonneg _)).trans ?_
    push_cast
    exact le_of_eq (by field_simp)
  simp only [frequencyEnergy,frequencyProfile,Function.curry_uncurry,Profile.energy,cushion]
  linarith only [hu,hp,hD,finite_nonneg A S Q Y z]

#print axioms core_price
end ErdosWoods.Comparison.Orders.Radicals
