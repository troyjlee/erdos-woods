import SpectralEdges

/-!
# The core gaps of the source never cross on an interacting edge
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Filtration
open Finset Stairs Comparator
open scoped Classical
variable {E X Y ι : Type} [Field E] {K d Z : ℕ}

namespace Extension.Request
variable {P : Extension X Y ι K d Z} (R : P.Request)

variable (c : X → X → ℝ)

def Controlled (P : Extension X Y ι K d Z) (a b : X → ι → ℕ) :=
  (∀ x ∈ P.core, ∀ y ∈ P.core, c x y + c y x ≠ 0 →
    ∀ i, a x i ≤ b x i ∨ b y i ≤ a y i) ∧
  (∀ x ∈ P.core, ∀ i, a x i - b x i ≤ 2*Z) ∧
  (∀ x ∉ P.core, ∀ i, a x i ≤ b x i ∧ b x i - a x i ≤ P.W x)

theorem first_gap : Controlled c P (full (P:=P)) R.high := by
  refine ⟨?_,?_,?_⟩
  · intro x _ y hy _ i
    right
    simp only [high,full,P.core_eq _ y hy,hy,ite_true]
    exact Nat.add_le_add_left (R.cap _ _) _
  · intro x hx i
    simp only [high,full,hx,ite_true]
    omega
  · intro x hx i
    have := P.envelope R.H R.main.cap x hx i
    simp only [high,full,hx,ite_false]
    omega

theorem second_gap (e : R.Edges c) : Controlled c P R.coreLine R.marked := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy h i
    rw [R.core_on hx, R.core_on hy, R.marked_on hx, R.marked_on hy]
    have hx₁ := R.cap (P.site x) i
    have hy₁ : R.L (P.site y) i ≤ R.H (P.site y) i := R.between _ _
    by_cases ht : R.tag x i
    · left
      rw [ite_eq_left ht]
      omega
    by_cases hu : R.tag y i
    · have hv : ¬ R.varies (P.site x) i :=
        fun hv => ht ((e x hx y hy h i hv (R.active y i hu)).mpr hu)
      left
      rw [R.fixed _ _ hv]
      exact Nat.le_add_right _ _
    · right
      rw [ite_eq_right hu]
      omega
  · intro x hx i
    rw [R.core_on hx,R.marked_on hx]
    have := R.cap (P.site x) i
    omega
  · intro x hx i
    rw [R.core_off hx,R.marked_off hx]
    have := P.envelope R.L (fun y i => (R.between y i).trans (R.main.cap y i)) x hx i
    omega

theorem entry {a b : X → ι → ℕ} (h : Controlled c P a b) (i : ι) (x y : X) :
    (c x y + c y x) * (Cost.gap (fun x => a x i) (fun x => b x i) x y : ℝ) ≤
      (↑(2*Z:ℕ):ℝ) * (if x ∈ P.core ∧ y ∉ P.core then
        |c x y + c y x| * (P.W y : ℝ) else 0) := by
  by_cases hx : x ∈ P.core
  · by_cases hy : y ∈ P.core
    · by_cases hw : c x y + c y x = 0
      · simp [hy,hw]
      · rcases h.1 x hx y hy hw i with he|he <;> simp [Cost.gap,hy,Nat.sub_eq_zero_of_le he]
    · rw [ite_eq_left ⟨hx,hy⟩]
      have hu : Cost.gap (fun x => a x i) (fun x => b x i) x y ≤ (2*Z) * P.W y :=
        Nat.mul_le_mul (h.2.1 x hx i) (h.2.2 y hy i).2
      exact (mul_le_mul (le_abs_self _) (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)
        (abs_nonneg _)).trans_eq (by rw [Nat.cast_mul]; ring)
  · simp [Cost.gap,hx,Nat.sub_eq_zero_of_le (h.2.2 x hx i).1]

variable [Fintype X] [Fintype ι] in
theorem price_le {a b : X → ι → ℕ} (h : Controlled c P a b) :
    Cost.price c a b ≤ overhead c P := by
  unfold Cost.price Cost.loss overhead
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  unfold Cost.exterior
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => entry c h i x y

#print axioms price_le
end Extension.Request
end ErdosWoods.Comparison.Orders.Filtration
