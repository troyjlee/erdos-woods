import SpectralRowSum

/-!
# Bounding the logarithmic determinant product by the marked row price
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

open ErdosWoods.Comparison.Orders.Symmetric (J rank pivotSq)

namespace Settings
variable {A t} (V : Settings A t m K d Z C)

def product (x : Board E F) :=
  (r.actual s (2*m)).multiplier (V.schedule r F) x

def archRows (x : Board E F) :=
  ∑ i : Rows (2*m), ((V.schedule r F).list m m x i:ℝ) *
    (archPivot r.z (r.image (r.cls F x)) (2*m) i + 1)

theorem product_ne (x : Board E F) : V.product r F x ≠ 0 :=
  (r.actual s (2*m)).multiplier_ne _ _

theorem bound_arch (x : Board E F) :
    archScalar (V.product r F x) ≤ V.archRows r F x := by
  let M := r.image (r.cls F x)
  let u (i : Rows (2*m)) := ((V.schedule r F).list m m x i:ℝ)
  let f (σ : E →+* ℂ) (i : Rows (2*m)) :=
    log (√(pivotSq (2*m) (chart r.z σ M) i))
  have h (σ : E →+* ℂ) :
      log ‖σ (V.product r F x)‖ ≤ ∑ i, u i * (f σ i + 1) := by
    have he := (r.actual s (2*m)).arch_bound (V.schedule r F) x σ
    change _ ≤ ∑ i, u i * (log (√(pivotSq (2*m) ((r.metricPair (r.cls F x)).map σ) i)) + 1) at he
    rw [r.metricPair_chart] at he
    exact he
  have h₁ := arch_embedding_sum (fun _ : InfinitePlace E => (1:ℝ))
  simp only [mul_one,Place.sum_weight_inf] at h₁
  rw [archScalar,arch_embedding_sum]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ)
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_comm,sum_div]
  refine sum_le_sum fun i _ => ?_
  change (∑ σ, u i * (f σ i + 1)) / _ ≤ u i * ((∑ σ, f σ i) / _ + 1)
  rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div,← h₁]

def normalized (x : Board E F) :=
  archHeight r.z (r.image (r.cls F x) 0) - archScalar (r.image (r.cls F x)).det / 2

def markTerm (x : Board E F) :=
  (F.main (r.cellLabel F x.1 x.2):ℝ) * normalized r F x

def detTerm (x : Board E F) :=
  archScalar (r.image (r.cls F x)).det / 2

theorem archRows_eq (x : Board E F) :
    V.archRows r F x =
    J (2*m) * markTerm r F x +
    ((2*m:ℕ):ℝ)*V.trace F x.2 * (gram (2*m) + Symmetric.rank (2*m)) +
    Symmetric.rank (2*m) * ((2*m:ℕ):ℝ)^2 * V.trace F x.2 * detTerm r F x := by
  unfold archRows
  simp_rw [V.row_eq]
  rw [r.arch_sum (r.image_det _)]
  unfold markTerm normalized detTerm
  push_cast
  ring

#print axioms archRows_eq
#print axioms bound_arch
end Settings
end ErdosWoods.Comparison.Orders.Radicals
