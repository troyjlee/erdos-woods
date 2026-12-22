import OrdersMonomials
import OrdersTwoRows

/-!
# Local coefficient bounds for a whole symmetric basis

All denominator slots and all ranks are handled at once. The input
pair of rows need not realize the full order. Integral rows are allowed
in the same frame as rows that use a pole.
-/

set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution OAI.NumberTheory.Transcendence.Arith.Gauge
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Topology
variable {ι : Type} [Fintype ι]
namespace Power
variable {n : ℕ} {M B : Pairing K} {q : ℕ} {z : K}

def Room (v : FinPlace K) (M B : Pairing K) (s : Fin 2 → ℝ) :=
  ∀ i, (⟨fun a => B a,s⟩ : Box K).Contains v (M i)

theorem monomial {s : Fin 2 → ℝ} (h : Room v M B s)
    {b : ℝ} (hz : v.abv z ≤ exp b) (n : ℕ) :
    ∃ A : Block K n, z • rho n M = A * rho n B ∧ ∀ i k,
      v.abv (A i k) ≤ exp (b+k.val*s 0+(n-k.val:ℕ)*s 1) := by
  unfold Room Box.Contains at h
  choose a ha he using h
  let C : Pairing K := Matrix.of a
  have eq : M = C * B := by
    ext i j
    rw [he i]
    simp [C,Finset.sum_apply,Matrix.mul_apply]
  refine ⟨z • rho n C,?_,fun i k => ?_⟩
  · rw [eq,rho_mul,Matrix.smul_mul]
  rw [Matrix.smul_apply,smul_eq_mul,map_mul,add_assoc,Real.exp_add]
  exact mul_le_mul hz (finite (M:=C) v (fun i => ha i 0) (fun i => ha i 1) i k)
    (v.abv.nonneg _) (exp_pos _).le

theorem integral {x : Row K} (h : ∀ j, v.abv (x j) ≤ 1)
    (hb : ∀ i j, v.abv (B i j) ≤ 1) (hu : v.abv B.det = 1) :
    (venue B q v).Contains v x := by
  have det : B.det ≠ 0 := by intro hn; rw [hn,map_zero] at hu; exact zero_ne_one hu
  let c : Row K :=
    ![(x 0 * B 1 1 - x 1 * B 1 0)/B.det, (x 1 * B 0 0 - x 0 * B 0 1)/B.det]
  have le (k i j) : v.abv (x k * B i j) ≤ 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (hb i j)).trans (h k)
  have ratio {a b : K} (ha : v.abv a ≤ 1) (h' : v.abv b ≤ 1) :
      v.abv ((a-b) / B.det) ≤ 1 := by
    rw [map_div₀,hu,div_one,sub_eq_add_neg]
    exact (v.isNonarchimedean a (-b)).trans (max_le ha (by simpa using h'))
  have bound (i : Fin 2) : v.abv (c i) ≤ 1 := by
    fin_cases i
    · exact ratio (le 0 1 1) (le 1 1 0)
    · exact ratio (le 1 0 0) (le 0 0 1)
  refine ⟨c,fun i => (bound i).trans (one_le_exp_iff.mpr ?_),?_⟩
  · fin_cases i
    · exact mul_nonneg (Nat.cast_nonneg _) (prime_log_pos _).le
    · exact le_rfl
  ext i
  fin_cases i <;> simp [venue,c,Fin.sum_univ_two] <;>
    field_simp <;> rw [Matrix.det_fin_two] <;> ring

omit [NumberField K] in
theorem span (M : Module.Basis (Fin 2) K (Row K)) (hz : z ≠ 0) (n : ℕ) :
    ∃ A : Block K n, A * (z • rho n (Matrix.of M)) = 1 := by
  let C : Pairing K := Matrix.of M
  have hi : IsUnit C := Matrix.linearIndependent_rows_iff_isUnit.mp M.linearIndependent
  have eq := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hi)
  exact ⟨z⁻¹ • rho n C⁻¹,by
    change z⁻¹ • rho n C⁻¹ * (z • rho n C) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,rho_inv n eq,inv_smul_smul₀ hz]⟩

end Power
#print axioms Power.monomial
#print axioms Power.integral
#print axioms Power.span
end ErdosWoods.Comparison.Orders.Discount
