import OrdersSweepPredict

/-! # Product rows with componentwise predecessor sets -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Sweep
open OAI.NumberTheory.Beal Cone ProbeCalculus Filter Finset
open NumberField Real
open scoped Classical

namespace Tensor
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {R Y : Λ → Type} [∀ l, Fintype (R l)] [∀ l, Fintype (Y l)]
variable {K : Type} [Field K] [NumberField K]
variable {M : ∀ l, Matrix (R l) (Y l) (𝓞 K)} {p : ∀ l, R l → Finset (R l)}
variable {w : ∀ l, Y l → ℝ} {D : ∀ l, R l → Emb K → ℝ}
variable {idx : ∀ l, R l → ℕ} {d : ∀ l, R l → ℝ}

def box {α : Type} [CommSemiring α] (M : ∀ l, Matrix (R l) (Y l) α) :
    Matrix (∀ l, R l) (∀ l, Y l) α :=
  Matrix.of fun i j => ∏ l, M l (i l) (j l)

def past (p : ∀ l, R l → Finset (R l)) (i : ∀ l, R l) :=
  univ.filter fun j : ∀ l, R l => j ≠ i ∧ ∀ l, j l = i l ∨ j l ∈ p l (i l)

def depth {α : Type} [AddCommMonoid α] (f : ∀ l, R l → α) (i : ∀ l, R l) :=
  ∑ l, f l (i l)

theorem earlier (hp : ∀ l i j, j ∈ p l i → idx l j < idx l i)
    (i j : ∀ l, R l) (h : j ∈ past p i) :
    depth idx j < depth idx i := by
  rcases (mem_filter.mp h).2 with ⟨he,hs⟩
  obtain ⟨a,ha⟩ := Function.ne_iff.mp he
  apply Finset.sum_lt_sum _ ⟨a,mem_univ _,hp _ _ _ ((hs a).resolve_left ha)⟩
  intro l _
  rcases hs l with h|h
  · rw [h]
  · exact (hp l _ _ h).le

theorem higher (hp : ∀ l i j, j ∈ p l i → d l i ≤ d l j)
    (i j : ∀ l, R l) (h : j ∈ past p i) :
    depth d i ≤ depth d j := by
  refine sum_le_sum fun l _ => ?_
  rcases (mem_filter.mp h).2.2 l with h|h
  · rw [h]
  · exact hp l _ _ h

theorem telescoping {P : Type} [CommRing P] {R : Type} [Fintype R]
    (i : R) (c f : R → P) :
    ∑ j, ((if i = j then 1 else 0) - c j) * f j =
      f i - ∑ j, c j * f j := by
  simp [sub_mul,sum_sub_distrib,ite_mul]

theorem tensor_sum {P : Type} [CommRing P]
    (i : ∀ l, R l) (c f : ∀ l, R l → P) :
    let g (l : Λ) (j : R l) := (if i l = j then (1:P) else 0) - c l j
    ∏ l, (f l (i l) - ∑ j, c l j * f l j) =
      (∏ l, f l (i l)) - ∑ j : ∀ l, R l,
        ((if i = j then 1 else 0) - ∏ l, g l (j l)) * ∏ l, f l (j l) := by
  dsimp only
  conv_rhs => simp [sub_mul,sum_sub_distrib,ite_mul]
  simp_rw [←telescoping]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ => Finset.prod_mul_distrib

#print axioms tensor_sum
end Tensor
end ErdosWoods.Comparison.Orders.Tree.Sweep
