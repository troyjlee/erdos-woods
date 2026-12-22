import SelectedCascadeHermite
/-! Extraction of a polynomial coefficient by finite Fourier orthogonality. -/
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

variable {n : ℕ} {z : ℂ}

theorem orthogonal (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {j k : ℕ} (hj : j < n) (hk : k < n) :
    (∑ e : Fin n, (z ^ j / z ^ k)^e.val) = if j = k then (n:ℂ) else (0:ℂ) := by
  have hp : z ≠ 0 := hz.ne_zero hn.ne'
  by_cases he : j = k
  · simp [he,div_self (pow_ne_zero _ hp)]
  have h : z ^ j / z ^ k ≠ 1 :=
    fun H => he (hz.pow_inj hj hk ((div_eq_one_iff_eq (pow_ne_zero _ hp)).mp H))
  rw [Fin.sum_univ_eq_sum_range,geom_sum_eq h,div_pow,pow_right_comm z j,
    pow_right_comm z k,hz.pow_eq_one]
  simp [he]

def angle (z : ℂ) (k : D → ℕ) (e : D → Fin n) :=
  ∏ i, (z ^ k i) ^ (e i).val

theorem cancel (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    {j k : D →₀ ℕ} (hj : ∀ i, j i < n) (hk : ∀ i, k i < n) :
    (∑ e : D → Fin n, angle z j e / angle z k e) =
      if j = k then (Fintype.card (D → Fin n):ℂ) else 0 := by
  unfold angle
  simp_rw [← prod_div_distrib,←div_pow]
  rw [←Fintype.prod_sum (fun (i : D) (u : Fin n) => (z ^ j i / z ^ k i)^u.val)]
  simp_rw [fun i => orthogonal hn hz (hj i) (hk i)]
  by_cases h : j = k
  · simp [h]
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h
  simp only [h, ↓reduceIte]
  apply prod_eq_zero (mem_univ i)
  simp [hi]

theorem ray (r : D → ℂ) (p : MvPolynomial D ℂ) (j : D →₀ ℕ) (e : D → Fin n) :
    eval (fun i => r i * z ^ (e i).val) p / angle z j e =
    ∑ k ∈ p.support, p.coeff k * (∏ i, r i ^ k i) * (angle z k e / angle z j e) := by
  rw [eval_eq,sum_div]
  apply sum_congr rfl
  intro k _
  have hg : (∏ i ∈ k.support, (r i * z ^ (e i).val) ^ k i) =
      ∏ i, (r i * z ^ (e i).val) ^ k i :=
    k.prod_fintype (fun i x => (r i * z ^ (e i).val)^x) (fun i => pow_zero _)
  rw [hg]
  simp_rw [mul_pow,pow_right_comm z _ (k _),prod_mul_distrib]
  unfold angle
  ring

theorem extraction (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (r : D → ℂ) {p : MvPolynomial D ℂ} (hp : p.totalDegree < n)
    {j : D →₀ ℕ} (hj : ∀ i, j i < n) :
    (∑ e : D → Fin n, eval (fun i => r i * z ^ (e i).val) p / angle z j e) =
    p.coeff j * (∏ i, r i ^ j i) * (Fintype.card (D → Fin n):ℂ) := by
  simp_rw [ray]
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single j]
  · rw [cancel hn hz hj hj]
    simp
  · intro k hk hne
    rw [cancel hn hz (fun i => ((le_degreeOf_of_mem_support i hk).trans
      (degreeOf_le_totalDegree p i)).trans_lt hp) hj]
    simp [hne]
  · intro h
    simp [notMem_support_iff.mp h]
#print axioms extraction
end Hermite
end ErdosWoods.Comparison.Orders.Cascade
