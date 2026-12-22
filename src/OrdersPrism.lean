import OrdersKernel
import OrdersMoments
import OAI.NumberTheory.Beal.Jets.PrismConstruction

/-!
# Symmetric pivot on the OAI Fontaine prism

The evaluation maps need only hit the unit ball. Choose the entry of
larger absolute value, then lift the bounded ratio by a bracket. This
constructs an integral, determinant-one pivot change in the actual
coefficient ring of the available Beal proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Symmetric
open Matrix NumberField OAI.NumberTheory.Beal.Jets

variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}
variable (P : Prism p E) (τ : Slot p E)

def Shear {R : Type} [CommRing R] (z : R) : Pairing R := !![1, -z; 0, 1]
def Turn (R : Type) [CommRing R] : Pairing R := !![0, -1; 1, 0]

section
variable {R : Type} [CommRing R]
theorem shear_product (z : R) : Shear z * Shear (-z) = 1 := by
  ext i j
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
    simp [Shear,Matrix.mul_apply,Fin.sum_univ_two]
theorem shear_det (z : R) : (Shear z).det = 1 := by simp [Shear]
theorem turn_product : Turn R * (-Turn R) = 1 := by
  ext i j
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;>
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl <;>
    simp [Turn,Matrix.mul_apply,Fin.sum_univ_two]
theorem turn_det : (Turn R).det = 1 := by simp [Turn]
end

theorem clear_first (M : Pairing P.R)
    (h : ‖P.ev τ (M 0 1)‖ ≤ ‖P.ev τ (M 0 0)‖) :
    ∃ z : P.R, P.eta τ ∣ (M * Shear z) 0 1 := by
  by_cases hz : P.ev τ (M 0 0) = 0
  · have hn : P.ev τ (M 0 1) = 0 := norm_le_zero_iff.mp (by simpa [hz] using h)
    exact ⟨0,by simp [← P.ker,Shear,Matrix.mul_apply,Fin.sum_univ_two,hn]⟩
  let z := P.ev τ (M 0 1) / P.ev τ (M 0 0)
  have h1 : ‖z‖ ≤ 1 := by
    rw [show z = _ from rfl,norm_div]
    exact (div_le_one (norm_pos_iff.mpr hz)).mpr h
  refine ⟨P.teich τ.1 z, ?_⟩
  have he : P.ev τ (P.teich τ.1 z) = z := P.ev_teich τ.1 τ.2 _ h1
  rw [← P.ker]
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  change P.ev τ (M 0 0 * -P.teich τ.1 z + M 0 1 * 1) = 0
  rw [mul_one,map_add,map_mul,map_neg,he,mul_neg]
  exact neg_add_eq_zero.mpr (mul_div_cancel₀ _ hz)

theorem pivot_exists (M : Pairing P.R) :
    ∃ A B : Pairing P.R, A*B=1 ∧ B*A=1 ∧ A.det=1 ∧ P.eta τ ∣ (M*A) 0 1 := by
  rcases le_total ‖P.ev τ (M 0 1)‖ ‖P.ev τ (M 0 0)‖ with h|h
  · obtain ⟨z,hz⟩ := clear_first P τ M h
    exact ⟨Shear z, Shear (-z), shear_product z, by simpa using shear_product (-z),
      shear_det z,hz⟩
  · have hh : ‖P.ev τ ((M * Turn P.R) 0 1)‖ ≤ ‖P.ev τ ((M * Turn P.R) 0 0)‖ := by
      simpa [Turn, Matrix.mul_apply, Fin.sum_univ_two] using h
    obtain ⟨z,hz⟩ := clear_first P τ _ hh
    have hi : -Turn P.R * Turn P.R = 1 := by simpa using (turn_product (R := P.R))
    refine ⟨Turn P.R * Shear z, Shear (-z) * -Turn P.R, ?_, ?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_assoc (Turn P.R),shear_product,mul_one,turn_product]
    · rw [← mul_assoc, mul_assoc (Shear (-z)),hi,mul_one]
      simpa using shear_product (-z)
    · rw [Matrix.det_mul,turn_det,shear_det,one_mul]
    · rwa [← mul_assoc]

theorem det_split {M : Pairing P.R} (hd : P.eta τ ∣ M 0 1) :
    P.ev τ M.det = P.ev τ (M 0 0) * P.ev τ (M 1 1) := by
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,(P.ker _ _).mpr hd,zero_mul,sub_zero]

theorem prism_kernel (M : Pairing P.R) (hne : P.ev τ M.det ≠ 0)
    (n j : ℕ) :
    ∃ A B : Pairing P.R, A * B = 1 ∧ B * A = 1 ∧ A.det = 1 ∧
      P.eta τ ∣ (M*A) 0 1 ∧
      (∀ c : Rows n → P.R,
       (∀ i : Rows n, P.eta τ ^ (i.val*(j+1)) ∣
          ∑ l, rho n (Matrix.diagonal ![P.eta τ ^ j,1] * M * A) i l * c l) ↔
          ∀ l : Rows n, P.eta τ ^ l.val ∣ c l) := by
  obtain ⟨A,B,ia,ib,hd,h⟩ := pivot_exists P τ M
  have hk := det_split P τ h
  rw [Matrix.det_mul,hd,mul_one] at hk
  have hn := mul_ne_zero_iff.mp (hk ▸ hne)
  have hr := isRegular_iff_mem_nonZeroDivisors.mpr (P.eta_regular τ)
  refine ⟨A,B,ia,ib,hd,h,fun c => ?_⟩
  simp only [mul_assoc]
  exact clear_shifted (P.ev τ) (P.ker τ) hr h hn.1 hn.2 c j

#print axioms prism_kernel
end ErdosWoods.Comparison.Orders.Symmetric
