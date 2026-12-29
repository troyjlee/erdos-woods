import Three.Decoupled.Frame
import Three.Levels.Budget

/-!
# Relative Gaussian discrepancy

The covariance forms for the difference and for the full Gaussian have the
same matrix up to scale. Comparing the two quadratic forms avoids replacing
the standard deviation by an upper bound on the sum of the coefficients.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.Decoupled
open w357961 w357961.w075803 w903466 w403962 w439130 w403962.w816080

variable {A : v746865} {d : v622112 A} {K : w444176 d 2}

def RelativeGap (K : w444176 d 2) (C ε : ℝ) : Prop :=
  ∀ P ∈ K.level.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ 2)) (a : σ × Fin 2 → ℝ≥0),
    w369767 (fun ω α => E α ω) →
    w560388.GaussianMid (K.level.w530544 P E a) (K.level.w515110 P E a) ∧
    C * dist (K.level.w530544 P E a) (K.level.w515110 P E a) ≤
      757 / 1000 * ε * w225675 (K.level.w530544 P E a)

theorem relative_gap {S : w361980 d 2} {b : ℕ} {J t C ε : ℝ} (p : Levels.Budget S b J t)
    (hC : 0 ≤ C) (h : C * (434 / 1000 / t ^ 2) ≤ 757 / 1000 * ε) :
    ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ 2)) (a : σ × Fin 2 → ℝ≥0),
    w369767 (fun ω α => E α ω) →
    w560388.GaussianMid (S.w530544 P E a) (S.w515110 P E a) ∧
    C * dist (S.w530544 P E a) (S.w515110 P E a) ≤
      757 / 1000 * ε * w225675 (S.w530544 P E a) := by
  intro P hP σ _ _ E a hE
  refine ⟨p.midpoint P hP E a hE, ?_⟩
  obtain ⟨κ₁, l₁, hz⟩ := (S.isExact P hP).zeta
  have hval : w225675 (S.w530544 P E a) ^ 2 =
      ∑ x, ∑ y, (a x : ℝ) * v376252 σ 2 S.κ' x y * a y := by
    rw [← w903466.w206583]
    exact hz.gram _ _ _ hE
  have hκ := p.tight.1.trans p.w001460.2.1
  have hcoeff : (2652 / 10000 * S.lam / t ^ 2) ^ 2 ≤
      (434 / 1000 / t ^ 2) ^ 2 * S.κ' := by
    rw [div_pow, div_pow, div_mul_eq_mul_div _ _ S.κ', mul_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    linarith only [hκ, sq_nonneg (S.lam : ℝ)]
  have hd : dist (S.w530544 P E a) (S.w515110 P E a) ≤
      (434 / 1000 / t ^ 2) * w225675 (S.w530544 P E a) := by
    refine le_of_sq_le_sq ((p.gram P hP E a hE).trans ?_)
      (mul_nonneg (by positivity) (w603083 _))
    rw [mul_pow, hval, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold v376252
    split_ifs
    · have hnn : 0 ≤ (a x : ℝ) * (min (x.2 : ℕ) y.2 + 1 : ℝ) * a y := by positivity
      linarith only [mul_le_mul_of_nonneg_left hcoeff hnn]
    · simp
  exact ((mul_le_mul_of_nonneg_left hd hC).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right h (w603083 _))

end ErdosWoods.Three.Decoupled
