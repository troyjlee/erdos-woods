import P.M15416

/-!
# A finite product variance estimate for nonnegative scores

If changing one coordinate of a function f changes it by at most
L, then the variance of f² is at most 2 n L² times its mean.
The proof conditions on the tail and uses a two-sample formula
for the variance on the first coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open Finset
open scoped BigOperators
section
variable {α : Type} [Fintype α] [Nonempty α]

private theorem square_mean (f : α → ℝ) :
    (𝔼 a, f a)^2 ≤ 𝔼 a, (f a)^2 := by
  have h : 0 ≤ 𝔼 a, (f a - (𝔼 b, f b))^2 :=
    expect_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,
    ← mul_expect,Fintype.expect_const] at h
  linarith

private theorem variance_one (f : α → ℝ) (c : ℝ)
    (h : ∀ a b, (f a - f b)^2 ≤ c * (f a + f b)) :
    (𝔼 a, (f a)^2) ≤ (𝔼 a, f a)^2 + c * (𝔼 a, f a) := by
  have l : (𝔼 a, 𝔼 b, (f a - f b)^2) ≤ 𝔼 a, 𝔼 b, c * (f a + f b) :=
    expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _ _
  simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,
    ← mul_expect,Fintype.expect_const] at l
  linarith

omit [Nonempty α] in
private theorem mean_cons {n : ℕ} (f : (Fin (n+1) → α) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin n → α, 𝔼 a : α, f (Fin.cons a x) := by
  let e := Fin.consEquiv (n:=n) (fun _ => α)
  let ff := fun z : α × (Fin n → α) => f (Fin.cons z.1 z.2)
  rw [← Fintype.expect_equiv e ff f (fun _ => rfl), Finset.expect_comm (f := fun x a => f (Fin.cons a x))]
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,← sum_div,ff]
  ring

theorem tensor_variance {n : ℕ} (f : (Fin n → α) → ℝ) (c : ℝ)
    (h : ∀ i : Fin n, ∀ x y, (∀ j, j ≠ i → x j = y j) →
      (f x - f y)^2 ≤ c * (f x + f y)) :
    (𝔼 x, (f x)^2) ≤ (𝔼 x, f x)^2 + n * c * (𝔼 x, f x) := by
  induction n with
  | zero =>
    have eq : ∀ x, f x = f (fun i => i.elim0) :=
      fun _ => congrArg f (Subsingleton.elim _ _)
    simp only [eq,Fintype.expect_const, Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    let g := fun x : Fin n → α => 𝔼 a : α, f (Fin.cons a x)
    have step (x : Fin n → α) :
        (𝔼 a : α, f (Fin.cons a x)^2) ≤ (g x)^2 + c * g x := by
      apply variance_one
      intro a b
      apply h 0
      intro j hj
      cases j using Fin.cases with
      | zero => exact (hj rfl).elim
      | succ k => simp
    have other : (𝔼 x, (g x)^2) ≤ (𝔼 x, g x)^2 + n * c * (𝔼 x, g x) := by
      apply ih g
      intro i x y hxy
      have l : (𝔼 a : α, (f (Fin.cons a x) - f (Fin.cons a y))^2) ≤
          𝔼 a : α, c * (f (Fin.cons a x) + f (Fin.cons a y)) := by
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
    rw [mean_cons,mean_cons f,Nat.cast_succ]
    change _ ≤ (𝔼 x, g x)^2 + ((n:ℝ)+1) * c * (𝔼 x, g x)
    linarith only [l,other]

end
end ErdosWoods.Three.Residue
