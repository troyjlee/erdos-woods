import SelectedCascadeNeumann
/-! Analytic responses require polynomials over a real coefficient ring only. -/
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
open Filter Topology MvPolynomial
namespace Approx
variable {I R : Type} [CommRing R] {c : R →+* ℂ} {Ω : (I → ℂ) → Prop}

theorem real {z : ℂ} (hc : Dense c) (h : star z = z) :
    ByPoly c Ω (fun _ => z) := by
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp h
  exact const hc r

theorem left (hc : Dense c) (M : Matrix D D ℂ) (hm : Mᴴ = Mᵀ)
    {f : (I → ℂ) → Matrix D D ℂ}
    (hf : ∀ i j, ByPoly c Ω (fun x => f x i j)) (i j) :
    ByPoly c Ω (fun x => (M * f x) i j) := by
  simp only [mul_apply]
  apply ByPoly.sum
  intro k
  exact (real hc (show star (M i k) = M i k from congrArg (fun N => N k i) hm)).mul
    (hf k j)

open Gate
variable (hc : Dense c) (G : Gate D) {f : (I → ℂ) → Matrix D D ℂ}
  (hf : ∀ i j, ByPoly c Ω (fun x => f x i j))

include hc hf

theorem wrap (i j) : ByPoly c Ω (fun x => G.wrap (f x) i j) := by
  have ht (i j) : ByPoly c Ω (fun x => (f x)ᵀ i j) := hf j i
  rcases i with i|i <;> rcases j with j|j
  · exact left hc _ G.realT hf i j
  · exact left hc _ (G.F_real.trans G.F_symm.symm) ht i j
  · exact (left hc _ (G.realC.trans G.symm.symm) hf i j).neg
  exact left hc G.Tᵀ (congrArg Matrix.transpose G.realT) ht i j

theorem response {r : ℝ} (h : ∀ x, Ω x → Damping (f x) r) (i j) :
    ByPoly c Ω (fun x => G.feedback (f x) i j) := by
  have hl := neumann (fun x => G.wrap (f x)) (wrap hc G hf)
    (fun x hx => (G.wrap_norm (h x hx)).trans_lt (h x hx).bound)
  simp only [feedback,inspect,mul_apply,submatrix_apply,id_eq]
  apply ByPoly.sum
  intro k
  apply (hl (.inl i) k).mul
  apply real hc
  rcases k with k|k
  · exact congrArg (fun M => M j k) (G.F_real.trans G.F_symm.symm)
  exact congrArg (fun M => M k j) G.realT

#print axioms response
end Approx
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
