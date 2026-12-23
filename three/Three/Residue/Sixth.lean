import Three.Residue.Fourth

/-!
# Sixth moment for the projection sampler

We allow a separate control function in the product variance estimate.
The variance of the cube then costs only a multiple of the fourth moment.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open Finset
open scoped BigOperators
section
variable {α : Type} [Fintype α] [Nonempty α]

open private square_mean mean_cons from Three.Residue.Variance

private theorem split (f b : α → ℝ) (c : ℝ)
    (h : ∀ a x, (f a - f x)^2 ≤ c * (b a + b x)) :
    (𝔼 a, (f a)^2) ≤ (𝔼 a, f a)^2 + c * (𝔼 a, b a) := by
  have l : (𝔼 a, 𝔼 b, (f a - f b)^2) ≤ 𝔼 a, 𝔼 x, c * (b a + b x) :=
    expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _ _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,
    ← mul_expect,Fintype.expect_const] at l
  linarith

private theorem variance_price {n : ℕ} (f b : (Fin n → α) → ℝ) (c : ℝ)
    (h : ∀ i : Fin n, ∀ x y, (∀ j, j ≠ i → x j = y j) →
      (f x - f y)^2 ≤ c * (b x + b y)) :
    (𝔼 x, (f x)^2) ≤ (𝔼 x, f x)^2 + n * c * (𝔼 x, b x) := by
  induction n with
  | zero =>
    have eq : ∀ x, f x = f (fun i => i.elim0) :=
      fun _ => congrArg f (Subsingleton.elim _ _)
    simp only [eq,Fintype.expect_const, Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    let g := fun x : Fin n → α => 𝔼 a : α, f (Fin.cons a x)
    let q := fun x : Fin n → α => 𝔼 a : α, b (Fin.cons a x)
    have step (x : Fin n → α) :
        (𝔼 a : α, f (Fin.cons a x)^2) ≤ (g x)^2 + c * q x := by
      apply split
      intro a b
      apply h 0
      intro j hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ k => simp
    have other : (𝔼 x, (g x)^2) ≤ (𝔼 x, g x)^2 + n * c * (𝔼 x, q x) := by
      apply ih g q
      intro i x y hxy
      have l : (𝔼 a : α, (f (Fin.cons a x) - f (Fin.cons a y))^2) ≤
          𝔼 a : α, c * (b (Fin.cons a x) + b (Fin.cons a y)) := by
        apply expect_le_expect
        intro a _
        apply h i.succ
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ k => simpa using hxy k (by simpa using hj)
      have e := (square_mean _).trans l
      rw [expect_sub_distrib,← mul_expect,expect_add_distrib] at e
      exact e
    have l := Finset.expect_le_expect (s:=univ) fun x _ => step x
    rw [expect_add_distrib,← mul_expect] at l
    rw [mean_cons,mean_cons f,mean_cons b,Nat.cast_succ]
    change _ ≤ (𝔼 x, g x)^2 + ((n:ℝ)+1) * c * (𝔼 x, q x)
    linarith only [l,other]

end

open w357961 w357961.w080701 w903466 w080701.Lift
open scoped NNReal
open private change_one from Three.Residue.Fourth

private theorem cube_difference {x y d : ℝ} (h : |x-y| ≤ d) :
    (x^3-y^3)^2 ≤ 9*d^2*(x^4+y^4) := by
  have a : (x-y)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have b : (x^2+x*y+y^2)^2 ≤ 9*(x^4+y^4) := by
    linarith only [sq_nonneg (x^2-y^2),sq_nonneg (x^2-x*y),sq_nonneg (x*y-y^2),
      sq_nonneg (x^2),sq_nonneg (y^2)]
  calc
    _ = (x-y)^2*(x^2+x*y+y^2)^2 := by ring
    _ ≤ d^2*(9*(x^4+y^4)) := by gcongr
    _ = _ := by ring

private theorem cube_mean {ι : Type} [Fintype ι] (F : ι → ℝ) :
    (𝔼 θ, (F θ)^3)^2 ≤ (𝔼 θ, (F θ)^2) * 𝔼 θ, (F θ)^4 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ F (fun θ => F θ ^ 2)
  simpa only [show ∀ z:ℝ, (z^2)^2 = z^4 from fun z => by ring,
    show ∀ z:ℝ, z*z^2=z^3 from fun z => by ring] using h

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
    [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
    {u : X} {R : ℝ} {N : ℕ}

theorem orbit_sixth (S : Subgroup w328301) [Fintype S] (hu : w225675 u ≤ R) (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (w114542 (w341542 θ u) N) (w123375 S u) ^ 6) ≤
      333 * (R ^ 2 / N)^3 := by
  let F := fun θ : Fin N → S => dist (w114542 (w341542 θ u) N) (w123375 S u)
  let c : ℝ := 9 * (2 * R / N)^2
  have v := variance_price (fun θ => (F θ)^3) (fun θ => (F θ)^4) c fun i x y e =>
    cube_difference ((abs_dist_sub_le _ _ _).trans (change_one hu i x y e))
  have m : 𝔼 θ, (F θ)^2 ≤ R ^ 2 / N := w791886 S hu hN
  have q : 𝔼 θ, (F θ)^4 ≤ 9*(R^2/N)^2 := orbit_fourth S hu hN
  have a : 0 ≤ c := by unfold c; positivity
  have p : 0 ≤ 𝔼 θ, (F θ)^4 := Finset.expect_nonneg fun _ _ => by positivity
  have cs := cube_mean F
  calc
    _ = 𝔼 θ, ((F θ)^3)^2 := by simp only [←pow_mul, F]
    _ ≤ _ := v
    _ ≤ (𝔼 θ, (F θ)^2) * (𝔼 θ, (F θ)^4) + N*c*(𝔼 θ, (F θ)^4) := add_le_add_left cs _
    _ ≤ (R^2/N)*(9*(R^2/N)^2) + N*c*(9*(R^2/N)^2) := by gcongr
    _ = 333*(R^2/N)^3 := by unfold c; field_simp; ring

end ErdosWoods.Three.Residue
