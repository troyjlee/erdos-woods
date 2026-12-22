import SelectedCascadeCharacter
/-! Cauchy coefficient bound on a product of circles, including degenerate radii. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix

namespace Hermite
open MvPolynomial
variable {D R S : Type} [Fintype D] [CommRing R] [CommRing S]

theorem cauchy (p : MvPolynomial D ℂ) (j : D →₀ ℕ)
    (r : D → ℝ) (hr : ∀ i, 0 ≤ r i) {B : ℝ}
    (h : ∀ x, (∀ i, ‖x i‖ = r i) → ‖eval x p‖ ≤ B) :
    ‖p.coeff j‖ * (∏ i, r i ^ j i) ≤ B := by
  obtain ⟨N,hN⟩ := Finite.bddAbove_range j
  let n := p.totalDegree + N + 1
  have hn : 0 < n := Nat.succ_pos _
  have hp : p.totalDegree < n := Nat.lt_succ_of_le (Nat.le_add_right ..)
  have hj (i) : j i < n := Nat.lt_succ_of_le ((hN (Set.mem_range_self i)).trans (Nat.le_add_left ..))
  let z := Complex.exp (2 * π * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have ht := extraction hn hz (fun i => r i) hp hj
  have h1 (e : D → Fin n) : ‖angle z j e‖ = 1 := by
    simp [angle,norm_prod,hz.norm'_eq_one hn.ne']
  have h2 (e : D → Fin n) (i) : ‖(r i:ℂ) * z ^ (e i).val‖ = r i := by
    simp [hz.norm'_eq_one hn.ne', abs_of_nonneg (hr i)]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hn' : (0:ℝ) < Fintype.card (D → Fin n) := by positivity

  refine le_of_mul_le_mul_right ?_ hn'
  have he := congrArg norm ht
  simp only [norm_mul,Complex.norm_natCast,norm_prod,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hr _)] at he
  rw [← he]
  refine (norm_sum_le ..).trans ?_
  apply le_trans (b := ∑ _ : D → Fin n, B)
  · apply sum_le_sum
    intro e _
    rw [norm_div,h1,div_one]
    exact h _ (h2 _)
  simp [mul_comm]
#print axioms cauchy
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
