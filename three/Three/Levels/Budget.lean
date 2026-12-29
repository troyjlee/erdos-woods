import Three.Residue.Exposed
import P.M32193

/-!
# Weighted height loss in the finite lift

The data are those of P.M32193, specialized to an additive cost of
at most λ² J / t. We charge this error against the actual row mass.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal BigOperators
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 w403962

variable {A : v746865} {d : v622112 A} {n : ℕ}

structure Budget (S : w361980 d n) (b : ℕ) (J t : ℝ) : Prop where
  w300989 : J ^ 9 / 2 ≤ S.w473136.card
  w110781 : ∀ P ∈ S.w473136, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  w475238 : J ^ 10 ≤ S.w475238
  w768481 : S.w768481 = 11 * t
  w888671 : S.w888671 ≤ t ^ 2
  raw : (S.rawLam : ℝ) = t * S.lam
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  w001460 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  moment : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → w080701.w523772 (S.w515110 P E a)
  midpoint : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → w560388.GaussianMid (S.w530544 P E a) (S.w515110 P E a)
  coupled : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → w560388.GaussianGap (S.w530544 P E a) (S.w515110 P E a)
  gram : ∀ P ∈ S.w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (S.w530544 P E a) (S.w515110 P E a) ^ 2 ≤
      ∑ x, ∑ y, (a x : ℝ) * v376252 σ n ((2652 / 10000 * S.lam / t^2)^2) x y * a y
  w199728 : 0 ≤ S.w199728 ∧ S.w199728 ≤ √(2 * n) * S.lam / t ^ 2
  aperture : S.w199728 ≤ (2652/10000 * √(n:ℝ)) * S.lam / t ^ 2
  w249695 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.w249695 k s ∧ S.w249695 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  w854715 : (S.w854715 : ℝ) ≤ t ^ (b + 5)
  w355152 : S.w355152 = 4 / t
  w192396 : 0 ≤ S.w192396 ∧ S.w192396 ≤ (S.lam : ℝ) ^ 2 * J / t
  w262189 : S.w262189 ≤ S.lam * (7071/1000 / t ^ 3 + 1 / t ^ 5)
  w954447 : 0 ≤ S.w954447 ∧ S.w954447 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  w128037 : S.w128037 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  w710886 : S.w710886 = J ^ 3
  η : S.η = J⁻¹ ^ 2
  tight : 3749/10000 * (S.lam : ℝ)^2 ≤ S.κ ∧ S.κ' ≤ 3751/10000 * (S.lam : ℝ)^2

theorem Budget.aperture_exact {S : w361980 d 2} {b : ℕ} {J t : ℝ} (h : Budget S b J t) :
    S.w199728 ≤ 376 / 1000 * S.lam / t ^ 2 := by
  refine h.aperture.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ S.lam.coe_nonneg) (sq_nonneg _))
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℕ) by norm_num)
  norm_num only [Nat.cast_ofNat] at sq ⊢
  nlinarith only [sq, sq_nonneg (√2 - (3760/2652:ℝ))]

theorem Budget.aperture_two {S : w361980 d 2} {b : ℕ} {J t : ℝ} (h : Budget S b J t) :
    S.w199728 ≤ 867 / 1000 * S.lam / t ^ 2 := by
  refine h.aperture.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ S.lam.coe_nonneg) (sq_nonneg _))
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ (2 : ℕ) by norm_num)
  norm_num only [Nat.cast_ofNat] at sq ⊢
  nlinarith only [sq, sq_nonneg (√2 - (8670/2652:ℝ))]

end ErdosWoods.Three.Levels
