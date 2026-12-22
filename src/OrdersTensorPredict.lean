import OrdersTensorRows

/-! # Product complex predictions preserve the exponential squared-norm bound -/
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

theorem off_diagonal (hp : ∀ l i j, j ∈ p l i → idx l j < idx l i)
    (i j : ∀ l, R l) (c : ∀ l, R l → ℂ)
    (hc : ∀ l r, r ∉ p l (i l) → c l r = 0)
    (h : j ∉ past p i) :
    ((if i = j then 1 else 0) - ∏ l, ((if i l = j l then 1 else 0) - c l (j l))) = 0 := by
  by_cases hij : i = j
  · subst j
    have ht (l) := hc l (i l) (fun he => (lt_irrefl _ (hp l _ _ he)))
    simp [ht]
  obtain ⟨l,hl⟩ : ∃ l, ¬(j l = i l ∨ j l ∈ p l (i l)) := by
    by_contra! he
    exact h (mem_filter.mpr ⟨mem_univ _,Ne.symm hij,he⟩)
  rw [ite_eq_right hij,prod_eq_zero (mem_univ l)]
  · simp
  · rw [hc l _ (fun H => hl (Or.inr H)),ite_eq_right (fun H => hl (Or.inl H.symm)),sub_zero]

omit [NumberField K] in
theorem predicted (hp : ∀ l i j, j ∈ p l i → idx l j < idx l i)
    (hs : ∀ l, Predicted (M l) (p l) (w l) (D l)) :
    Predicted (box M) (past p) (depth w) (fun i σ => ∑ l, D l (i l) σ) := by
  intro i σ
  choose c hc he using fun l => hs l (i l) σ
  let z j := (if i = j then 1 else 0 : ℂ) -
    ∏ l, ((if i l = j l then 1 else 0) - c l (j l))
  refine ⟨z,fun j h => off_diagonal hp i j c hc h,?_⟩
  let F l a := (σ (M l (i l) a : K) - ∑ j, c l j * σ (M l j a : K)) *
    (exp (w l a) : ℂ)
  have hr (a : ∀ l, Y l) :
      (σ (box (α:=𝓞 K) M i a : K) - ∑ j, z j * σ (box (α:=𝓞 K) M j a : K)) *
        (exp (depth w a) : ℂ) = ∏ l, F l (a l) := by
    simp only [depth,F,box,Matrix.of_apply,map_prod,Real.exp_sum,
      Complex.ofReal_prod,prod_mul_distrib]
    exact congrArg (· * ∏ l, (exp (w l (a l)) : ℂ))
      (tensor_sum i c (fun l j => σ (M l j (a l):K))).symm
  simp only [hr,norm_prod,←prod_pow]
  rw [←Fintype.prod_sum (κ:=Y) (fun l a => ‖F l a‖^2)]
  rw [Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun l _ => sum_nonneg fun a _ => sq_nonneg _) (fun l _ => he l)

#print axioms predicted
end Tensor
end ErdosWoods.Comparison.Orders.Tree.Sweep
