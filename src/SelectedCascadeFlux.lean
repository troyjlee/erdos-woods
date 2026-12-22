import SelectedCascadeNetwork
/-! A root test reduced to a holomorphic sum independent of the testing vector. -/
set_option autoImplicit false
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
variable {G : Gate D} {R : Matrix D D ℂ} {h b w l w₀ l₀ : D → ℂ}

def amount (R : Matrix D D ℂ) (h w l : D → ℂ) :=
  star h ⬝ᵥ R *ᵥ w + h ⬝ᵥ l

theorem Runs.reciprocity (s : G.Runs R h b w l) (z : G.Runs R h 0 w₀ l₀) :
    amount R h w l = amount R h w₀ l₀ + w₀ ⬝ᵥ b := by
  have hp := G.pairing (h + R *ᵥ w₀) ((0:D → ℂ) + Rᵀ *ᵥ l₀)
    (h + R *ᵥ w) (b + Rᵀ *ᵥ l)
  rw [← z.head,← s.head,← sub_eq_iff_eq_add'.mpr z.rear,← sub_eq_iff_eq_add'.mpr s.rear,
    zero_add] at hp
  simp only [amount,dotProduct_add,add_dotProduct,dotProduct_sub,sub_dotProduct,
    dotProduct_transpose_mulVec,dotProduct_comm (R *ᵥ w₀),dotProduct_comm (Rᵀ *ᵥ l₀),
    dotProduct_comm l₀ h,dotProduct_comm h (star h)] at hp ⊢
  linear_combination -hp

variable {E : Type} [Fintype E]

structure Socket (R : Matrix D D ℂ) (B : Matrix E D ℂ) (r : ℝ) : Prop where
  output : ∀ w, size (R *ᵥ w) + size (B *ᵥ w) ≤ size w
  input : ∀ l x, size (-(Bᵀ *ᵥ x) + Rᵀ *ᵥ l) ≤ size l + (r^2) * size x

variable {B : Matrix E D ℂ} {r : ℝ}

theorem Runs.peak (g : Socket R B r) (x : E → ℂ)
    (s : G.Runs R h (-(Bᵀ *ᵥ x)) w l) (z : G.Runs R h 0 w₀ l₀) :
    (x ⬝ᵥ (B *ᵥ w₀ + B *ᵥ w)).re - size x +
      (1 - r^2)/2 * size x ≤ (amount R h w₀ l₀).re := by
  have hc := s.flux
  change _ = 2 * (amount R h w l).re at hc
  rw [s.reciprocity z,dotProduct_neg,dotProduct_transpose_mulVec,Complex.add_re,
    Complex.neg_re] at hc
  rw [dotProduct_add,Complex.add_re]
  linarith only [hc,g.input l x,g.output w,size_neg_le x (B *ᵥ w)]

#print axioms Runs.peak
end Gate
end Jacobi
end ErdosWoods.Comparison.Orders.Cascade
