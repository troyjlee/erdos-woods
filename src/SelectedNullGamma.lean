import SelectedNullMoments

/-!
# The direct and conjugate archimedean rectangles

At equal labels we use the regularized logarithmic kernel, including
the full diagonal normalization. At conjugate labels we reflect the
second interval. Both kernels use reciprocal coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Trace
open scoped ComplexConjugate

def directAt (x y : ℝ) := (-2*G*min x y + entropy |x-y| + 2*entropy (min x y))/4
def reflectAt (x y : ℝ) := -entropy (x+y)/4

def shell (K : ℝ → ℝ → ℝ) (I J : A.Piece) :=
  rect K (1/I.val.hi) (1/I.val.lo) (1/J.val.hi) (1/J.val.lo)

theorem shell_eq (k : Mode) (I J : A.Piece) :
    shell A (Null.kernel k) I J =
      shell A directAt I J + k.sign * shell A reflectAt I J := by
  simp only [shell,rect,Null.kernel,directAt,reflectAt]
  ring

def boardGamma (c : Gal(E/ℚ)) (a : Weight A E) :=
  ∑ I : A.Piece, ∑ J : A.Piece,
    ((∑ g, (a g I:ℝ) * a g J) * shell A directAt I J +
      (∑ g, (a g I:ℝ) * a (c*g) J) * shell A reflectAt I J)

variable (c : Gal(E/ℚ))

theorem direct_sum (I J : A.Piece) :
    (∑ g, (r.strands A w g I:ℝ) * r.strands A w g J) =
      Fintype.card Gal(E/ℚ) *
        (stripe A w .principal I * stripe A w .principal J +
          stripe A w .twisted I * stripe A w .twisted J) :=
  r.color_mul (fun b => (w b I:ℝ)) (fun b => (w b J:ℝ))

theorem reflect_sum (hs : ∀ g, r.shade (c*g) = !r.shade g) (I J : A.Piece) :
    (∑ g, (r.strands A w g I:ℝ) * r.strands A w (c*g) J) =
      Fintype.card Gal(E/ℚ) *
        (stripe A w .principal I * stripe A w .principal J -
          stripe A w .twisted I * stripe A w .twisted J) := by
  let f := fun b => (w b I:ℝ)
  let g := fun b => (w b J:ℝ)
  have h₁ : component .principal (fun b => g (!b)) = component .principal g := by
    simp only [component,Mode.sign,Bool.not_true,Bool.not_false];ring
  have h₂ : component .twisted (fun b => g (!b)) = -component .twisted g := by
    simp only [component,Mode.sign,Bool.not_true,Bool.not_false];ring
  have hh := r.color_mul f (fun b => g (!b))
  rw [h₁,h₂,mul_neg,← sub_eq_add_neg] at hh
  simp only [strands,hs]
  exact hh

def projectedGamma (k : Mode) :=
  ∑ I, ∑ J, stripe A w k I * stripe A w k J * shell A (Null.kernel k) I J

theorem split_gamma (hs : ∀ g, r.shade (c*g) = !r.shade g) :
    boardGamma A c (r.strands A w) =
      Fintype.card Gal(E/ℚ) * (projectedGamma A w .principal + projectedGamma A w .twisted) := by
  rw [boardGamma,projectedGamma,projectedGamma,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [r.direct_sum,r.reflect_sum _ _ c hs,shell_eq,shell_eq]
  simp only [Mode.sign]
  ring

theorem board_gamma (hs : ∀ g, r.shade (c*g) = !r.shade g)
    (h : Null.Paired A w D H N f) :
    boardGamma A c (r.strands A w) = Fintype.card Gal(E/ℚ) *
      (D * Null.arch .principal (D*H*N) (f .principal) (f .principal) +
        D * Null.arch .twisted (D*H*N) (f .twisted) (f .twisted)) := by
  have he (k : Mode) : projectedGamma A w k = D * Null.arch k (D*H*N) (f k) (f k) :=
    (h.represents k).arch (h.represents k) k
  rw [r.split_gamma _ _ c hs,he,he]

#print axioms board_gamma
end ErdosWoods.Comparison.Orders.Radicals
