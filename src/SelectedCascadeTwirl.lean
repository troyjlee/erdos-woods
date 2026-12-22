import SelectedCascadeOrbit
import SelectedCascadeCharacter
/-! Fourier averaging of all columns by a single common phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open scoped Matrix.Norms.L2Operator
open Matrix
namespace Jacobi
variable {D : Type} [Fintype D]

namespace Gate
variable (G : Gate D) (R : Matrix D D ℂ) (h : D → ℂ)

theorem rotate (c : ℂ) : G.wrap (c • R) = c • G.wrap R := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [wrap,Matrix.transpose_smul]

theorem twist_single (c : ℂ) (k : ℕ) :
    G.single (c • R) h k = (c^k) • G.single R h k := by
  rw [single,rotate,smul_pow,smul_mulVec,single]

theorem twist_left (c : ℂ) (k : ℕ) :
    G.leftPart (c • R) h k = c^(k+1) * G.leftPart R h k := by
  rw [leftPart,twist_single,smul_mulVec,dotProduct_smul]
  have he : (c^k • G.single R h k) ∘ Sum.inl = c^k • (G.single R h k ∘ Sum.inl) := rfl
  rw [he,mulVec_smul,dotProduct_smul]
  simp only [smul_eq_mul,leftPart,pow_succ']
  ring

theorem twist_right (c : ℂ) (k : ℕ) :
    G.rightPart (c • R) h k = c^k * G.rightPart R h k := by
  rw [rightPart,twist_single]
  have he : (c^k • G.single R h k) ∘ Sum.inr = c^k • (G.single R h k ∘ Sum.inr) := rfl
  rw [he,dotProduct_smul]
  rfl

theorem average {m n : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z m) (hn : 0 < n) (hm : n < m) :
    ∑ j : Fin m, G.approx (z^j.val • R) h n =
      (m:ℂ) * G.rightPart R h 0 := by
  have hsum (k : ℕ) (hk : k < m) :
      ∑ j : Fin m, (z^j.val)^k = if k = 0 then (m:ℂ) else 0 := by
    simp_rw [pow_right_comm z _ k]
    simpa using Hermite.orthogonal (hn.trans hm) hz hk (hn.trans hm)
  simp only [approx,twist_left,twist_right]
  rw [sum_comm]
  have he (k) (hk : k ∈ range n) :
      (∑ j : Fin m, ((z^j.val)^(k+1)*G.leftPart R h k + (z^j.val)^k*G.rightPart R h k)) =
      if k = 0 then (m:ℂ)*G.rightPart R h k else 0 := by
    have h := mem_range.mp hk
    rw [sum_add_distrib,←sum_mul,←sum_mul,hsum _ (lt_of_le_of_lt h hm),hsum _ (h.trans hm)]
    simp [ite_mul]
  rw [sum_congr rfl he]
  simp [hn]

end Gate
#print axioms Gate.average
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
