import SelectedNullFlatCost

/-!
# Fixed-field estimates for arbitrary test lines

The finite contact has the favorable sign. The absolute different is
supported on the primes dividing the ordinary discriminant.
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


theorem discr_unit {p : Nat.Primes} {a : ℤ} (ha : ¬ p.val ∣ a.natAbs) :
    ‖(a:ℂ_[p])‖ = 1 := by
  have hn : a.natAbs ≠ 0 := by rintro h;exact ha (h ▸ dvd_zero _)
  have hv := (VExact.natCast (p:=p.val) hn).coe
  rw [PadicComplex.coe_eq,map_natCast,padicValNat.eq_zero_of_not_dvd ha,
    Nat.cast_zero,VExact,neg_zero,Real.rpow_zero] at hv
  cases a with
  | ofNat n => simpa using hv
  | negSucc n =>
    rw [Int.cast_negSucc,norm_neg]
    simpa using hv

def fullDifferent (E : Type) [Field E] [NumberField E] :=
  localDifferent E (discr E).natAbs.primeFactors

omit [IsGalois ℚ E] in
theorem different_upper : localDifferent E S ≤ fullDifferent E := by
  let T := (discr E).natAbs.primeFactors
  let U := (points E S) ∩ (points E T)
  have he : localDifferent E S =
      ∑ v ∈ U, v.place.weight * different v.resPrime E := by
    symm
    apply sum_subset inter_subset_left
    intro v hv hu
    have hd : ¬ v.resPrime.val ∣ (discr E).natAbs := fun h =>
      hu (mem_inter.mpr ⟨hv,mem_points.mpr
        (Nat.mem_primeFactors.mpr ⟨v.resPrime.prop,h,Int.natAbs_ne_zero.mpr (discr_ne_zero E)⟩)⟩)
    simp [different,discr_unit hd]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun v _ _ =>
    mul_nonneg v.place.weight_pos.le (different_nonneg _ _)

theorem different_positive (E : Type) [Field E] [NumberField E] (S : Finset ℕ) :
    0 ≤ localDifferent E S :=
  sum_nonneg fun v _ => mul_nonneg v.place.weight_pos.le (different_nonneg _ _)

theorem finite_nonneg (z : Weight A E) : 0 ≤ finitePair A S Q Y z := by
  unfold finitePair Haar.Division.estimate
  apply sum_nonneg
  intro v _
  refine mul_nonneg v.place.weight_pos.le (sum_nonneg fun i _ => mul_nonneg i.width_pos.le ?_)
  simp only [interaction,cross]
  exact div_nonneg (List.sum_nonneg (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact (Q v).w_nonneg ..)) (by norm_num)

#print axioms different_upper
#print axioms finite_nonneg
end ErdosWoods.Comparison.Orders.Radicals
