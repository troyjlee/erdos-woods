import SpectralEmbeddingFee
import SpectralGaugePad

/-!
# Averaging the calibrated quadratic forms over all complex embeddings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open Cascade
open scoped ComplexConjugate Classical Topology BigOperators
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {t : ℚ}
    (r : Radicals t E) (σ : E →+* ℂ)
variable {D : Type} (g : D → Gal(E/ℚ)) (B : D → Band)
variable [Fintype D]
local notation "ΣE" => E →+* ℂ

def meanFee := 𝔼 σ : ΣE, archFee σ g B

structure Readings where
  gauge : (E →+* ℂ) → Gauge B
  value : ∀ (σ : ΣE) (x : E),
    (gauge σ).value (evaluated σ g x) = ∑ i, (B i).width * ‖σ (g i x)‖^2

variable {g B}
namespace Readings
variable (a : Readings g B)

def diagonal := 𝔼 σ : ΣE, ∑ i, (a.gauge σ).G i i
def meanShift (e : ℝ) := 𝔼 σ : ΣE, (a.gauge σ).shift e

include r in
theorem obtain_readings (h : Separated g B) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Readings g B, a.meanShift 0 ≤ meanFee g B + Axis.total B * log (2*π)/2 + ε := by
  choose G hc hv using fun σ : ΣE => r.reference_fee σ g B h he
  refine ⟨⟨G,hv⟩,?_⟩
  simp only [meanShift,Gauge.shift_zero,meanFee]
  exact (expect_le_expect (fun σ _ => hc σ)).trans_eq (by
    rw [expect_add_distrib,expect_add_distrib,expect_const univ_nonempty,
      expect_const univ_nonempty])

omit [NumberField E] [IsGalois ℚ E] in
def twistEmbedding (h : Gal(E/ℚ)) : (ΣE) ≃ (ΣE) where
  toFun σ := σ.comp h.toRingHom
  invFun σ := σ.comp h.symm.toRingHom
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

omit [IsGalois ℚ E] in
theorem mean_value (x : E) :
    (𝔼 σ : ΣE, (a.gauge σ).value (evaluated σ g x)) =
      Axis.total B * (𝔼 σ : ΣE, ‖σ x‖^2) := by
  simp only [a.value,expect_sum_comm,←mul_expect,Axis.total,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  exact Fintype.expect_equiv (twistEmbedding (g i)) _ _ (fun _ => rfl)

variable {X : Type} [Fintype X] (x : X → E)

def energy (x : X → E) := 𝔼 u, 𝔼 σ : ΣE, ‖σ (x u)‖^2

omit [IsGalois ℚ E] in
theorem mean_moment :
    (𝔼 σ : ΣE, (a.gauge σ).moment (fun u => evaluated σ g (x u))) =
      (Axis.total B * energy x + a.diagonal) / 2 := by
  simp only [Gauge.moment,
    div_eq_mul_inv,←expect_mul,expect_add_distrib,diagonal]
  rw [expect_comm]
  simp only [a.mean_value,←mul_expect,energy]
  congr! 7

#print axioms mean_moment
end Readings

end ErdosWoods.Comparison.Orders.Radicals
