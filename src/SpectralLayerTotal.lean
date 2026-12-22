import SpectralJetMatch

/-!
# Count marked increments over every slot and layer
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {R A : Type} [Fintype R] [Fintype A]
  (q : A → R → ℕ) (f : A → R ≃ R) (w : A → ℝ) (h : R → ℝ) (H : ℝ)

def load (j : R) := ∑ x, w x * q x (f x j)

def credits (J : R → ℝ) (h : R → ℝ) (H : ℝ) := ∑ j, (H-h j)*J j

theorem layer_total (v : R → ℕ) (p : R ≃ R) {m : ℕ} (hm : ∀ j, v j ≤ m) :
    (∑ a ∈ range m, ∑ j ∈ layerSet v p (a+1), (H-h j)) =
      ∑ j, (H-h j) * v (p j) := by
  simp only [layerSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [←sum_filter]
  have he : ((range m).filter fun a => a+1 ≤ v (p j)) = range (v (p j)) := by
    ext i
    rw [mem_filter,mem_range,mem_range]
    have := hm (p j)
    omega
  rw [he,sum_const,card_range,nsmul_eq_mul,mul_comm]

theorem slot_total {m : ℕ} (hm : ∀ x j, q x j ≤ m) :
    (∑ x, w x * ∑ a ∈ range m, ∑ j ∈ layerSet (q x) (f x) (a+1), (H-h j)) =
      credits (load q f w) h H := by
  simp_rw [fun x => layer_total h H (q x) (f x) (hm x)]
  simp only [load,credits,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem load_total : ∑ j, load q f w j = ∑ x, w x * (∑ j, (q x j:ℝ)) := by
  rw [show (∑ j, load q f w j) = ∑ x, ∑ j, w x * q x (f x j) from sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_sum,Equiv.sum_comp (f x) (fun j => (q x j:ℝ))]

#print axioms slot_total

end ErdosWoods.Comparison.Orders.Metric
