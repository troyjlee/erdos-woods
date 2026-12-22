import SpectralMixedPredictor

/-!
# The shifted cost has fixed finite support independent of the sampled panel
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


theorem field_size : (Module.finrank ℚ E:ℝ) = Fintype.card Gal(E/ℚ) := by
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]

theorem field_lifts : (Module.finrank ℚ E:ℝ) = r.lifts.degree * (2:ℝ) := by
  rw [field_size]
  simpa using r.lifts.sum (fun _ => 1)

def fullRate (E : Type) [Field E] [NumberField E] (y : ℕ) (j : Row) :=
  ∑ v ∈ points E (support y), v.place.weight * flagRate (Row.ratio y j) v.resPrime.val

def shiftError (E : Type) [Field E] [NumberField E] (y : ℕ) (j : Row) (n : ℕ) :=
  Symmetric.rank n * n * (Module.finrank ℚ E:ℝ) * fullRate E y j / 2

omit [IsGalois ℚ E] in
theorem full_rate_eq (E : Type) [Field E] [NumberField E] (j : Row)
    (hy : 0 < y) (sub : support y ⊆ B) :
    fullRate E y j =
      ∑ v ∈ points E B, v.place.weight * flagRate (Row.ratio y j) v.resPrime.val := by
  unfold fullRate
  apply sum_subset (fun v hv => mem_points.mpr (sub (mem_points.mp hv)))
  intro v _ hn
  have hz := (units_outside hy v.resPrime.property (mt mem_points.mpr hn) j).2.2
  simp [flagRate,rate,Nat.factorization_eq_zero_of_not_dvd hz,effWeight_zero]

omit [IsGalois ℚ E] in
theorem flag_at (h : v ∈ points E B) :
    r.flagLog B v = flagRate (Row.ratio y j) v.resPrime.val * log 2 := by
  rw [flagLog,r.flag_height ((r.selectedFlags B).twelfth v h)]
  unfold selectedFlags
  dsimp
  ring

theorem total_shift (hy : 0 < y) (sub : support y ⊆ B) (u : ℝ) :
    let a (v : FinPlace E) := u * flagRate (Row.ratio y j) v.resPrime.val / 2
    (∑ v ∈ points E B, v.place.weight *
      ((Module.finrank ℚ E:ℝ) * J n * a v * log 2 +
       Symmetric.rank n * n * a v * Module.finrank ℚ E)) =
      u * (r.gridFlag n B + shiftError E y j n) := by
  dsimp only
  rw [gridFlag,flagsPaid,priceScale,shiftError,full_rate_eq E j hy sub]
  rw [mul_sum,mul_sum,Finset.sum_div,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [r.flag_at v hv,r.field_lifts]
  ring

#print axioms total_shift

end ErdosWoods.Comparison.Orders.Radicals
