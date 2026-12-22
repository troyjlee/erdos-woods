import SelectedCascadePeak
/-! Strict triangular matrices indexed by endpoint scores, including ties. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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

theorem triangular_unit {M : Matrix D D ℝ} (w : D → ℝ)
    (diag : ∀ i, 0 < M i i) (s : ∀ i j, M i j ≠ 0 → i = j ∨ w j < w i) :
    IsUnit M := by
  rw [← mulVec_injective_iff_isUnit]
  intro x y he
  by_contra hxy
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hxy
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter (fun k => x k ≠ y k)) w
    ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have h : M *ᵥ (x-y) = 0 := by rw [mulVec_sub, he,sub_self]
  have h' := congrFun h i
  simp only [mulVec,dotProduct, Pi.sub_apply,Pi.zero_apply] at h'
  rw [sum_eq_single i] at h'
  · exact mul_ne_zero (diag i).ne' (sub_ne_zero.mpr (mem_filter.mp hi).2) h'
  · intro j _ hj
    by_cases hm : M i j = 0
    · rw [hm,zero_mul]
    have : x j = y j := by
      by_contra hn
      have h' := hmin j (mem_filter.mpr ⟨mem_univ _,hn⟩)
      exact (not_lt.mpr h') ((s i j hm).resolve_left (Ne.symm hj))
    rw [this,sub_self,mul_zero]
  exact fun h => (h (mem_univ i)).elim

structure Setup (D : Type) [Fintype D] where
  G : Matrix D D ℝ
  K : Matrix D D ℝ
  L : Matrix D D ℝ
  U : Matrix D D ℝ
  herm : Gᵀ = G
  symm : Kᵀ = K
  isoU : IsUnit U
  isoL : IsUnit L
  unit : Uᵀ * G * U = 1
  schur : Lᵀ * L = G - K * (U * Uᵀ) * K

def setup {B : D → Band} (g : Gauge B) : Setup D where
  G := g.G
  K := g.K
  L := g.L
  U := g.U
  herm := g.herm
  symm := g.symm
  isoU := triangular_unit (fun i => -(B i).hi) g.posU (fun i j h =>
    (g.triangularU i j h).imp_right neg_lt_neg)
  isoL := triangular_unit (fun i => (B i).lo) g.posL g.triangularL
  unit := g.unit
  schur := g.schur

#print axioms setup
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
