import SelectedCascadePotential
/-! A finite Taylor sum for the simultaneous holomorphic price. -/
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
open Filter Topology
variable (G : Gate D) (R : Matrix D D ℂ) (h : D → ℂ)

def single (k : ℕ) := (G.wrap R)^k *ᵥ G.drive h 0
def leftPart (k : ℕ) := star h ⬝ᵥ R *ᵥ (G.single R h k ∘ Sum.inl)
def rightPart (k : ℕ) := h ⬝ᵥ (G.single R h k ∘ Sum.inr)

def approx (n : ℕ) := ∑ k ∈ range n, (G.leftPart R h k + G.rightPart R h k)

theorem expand (n : ℕ) :
    G.approx R h n =
      let z := (∑ k ∈ range n, (G.wrap R)^k) *ᵥ G.drive h 0
      amount R h (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  have he (f : D → D ⊕ D) :
      ((∑ k ∈ range n, (G.wrap R)^k) *ᵥ G.drive h 0) ∘ f =
       ∑ k ∈ range n, G.single R h k ∘ f := by
    ext i : 1
    simp [single,Matrix.sum_mulVec]
  simp only [approx,he,amount,leftPart,rightPart,sum_add_distrib,Matrix.mulVec_sum,dotProduct_sum]

theorem constant (A : Setup D) (x : D → ℂ) :
    (A.gate.rightPart R (A.enter x) 0).re = A.value x := by
  rw [rightPart,single,pow_zero,one_mulVec,drive,Sum.elim_comp_inr,mulVec_zero,zero_sub,
    dotProduct_add,dotProduct_neg,dotProduct_comm (A.enter x) (star _)]
  rw [Setup.value, A.norm_enter, ← A.sym_enter]
  simp [sub_eq_add_neg]

theorem approx_lim {n : ℕ → ℕ} {R : ℕ → Matrix D D ℂ} {M : Matrix D D ℂ}
    {x : ℕ → D → ℂ} {h : D → ℂ} {r : ℝ}
    (hn : Tendsto n atTop atTop) (d : Damping M r)
    (hR : Tendsto R atTop (𝓝 M)) (hx : Tendsto x atTop (𝓝 h)) :
    Tendsto (fun i => G.approx (R i) (x i) (n i)) atTop (𝓝 (G.potential M h)) := by
  have hsum := sum_inverse hn ((G.wrap_cont.tendsto M).comp hR) ((G.wrap_norm d).trans_lt d.bound)
  have hf := tendsto_pi_nhds.mp (lim_move hsum ((G.drive_cont.tendsto h).comp hx))
  simp only [expand]
  exact amount_limit hR hx (tendsto_pi_nhds.mpr fun i => hf (.inl i))
    (tendsto_pi_nhds.mpr fun i => hf (.inr i))

end Gate
#print axioms Gate.approx_lim
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
