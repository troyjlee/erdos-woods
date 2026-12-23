import Three.Bridge.Spaces

/-!
# Clearing a rational parameter before interpolation

The low coordinates move along a Laurent curve with exponents −1, 0, 1.
Clearing the denominator to the total low degree doubles that degree, and
retains every required multiplicity away from zero.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Bridge.Curve
open Finset Polynomial

variable {ι K : Type} [Field K] (w : ι → ℕ) (n : ℕ)
  (R : ι → K[X]) (f : MvPolynomial ι K)

def clear : K[X] :=
  ∑ d ∈ f.support, C (f.coeff d) *
    (X^(n - Finsupp.weight w d) * ∏ i ∈ d.support, R i ^ d i)

theorem bound (hf : ∀ d ∈ f.support, Finsupp.weight w d ≤ n)
    (hr : ∀ i, (R i).natDegree ≤ 2*w i) :
    (clear w n R f).natDegree ≤ 2*n := by
  apply natDegree_sum_le_of_forall_le
  intro d hd
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  have h : (∏ i ∈ d.support, R i ^ d i).natDegree ≤ 2*Finsupp.weight w d := by
    rw [Finsupp.weight_apply,Finsupp.sum,mul_sum]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [smul_eq_mul,mul_left_comm]
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hr i))
  specialize hf d hd
  omega

theorem eval_clear (hf : ∀ d ∈ f.support, Finsupp.weight w d ≤ n)
    (u : K) (v : ι → K) (hr : ∀ i, (R i).eval u = u ^ w i * v i) :
    (clear w n R f).eval u = u^n * MvPolynomial.eval v f := by
  rw [clear, eval_finsetSum, MvPolynomial.eval_eq, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_prod,hr,mul_pow,prod_mul_distrib,← pow_mul,
    prod_pow_eq_pow_sum]
  have h : (∑ i ∈ d.support, w i * d i) = Finsupp.weight w d := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    exact sum_congr rfl fun i _ => by rw [smul_eq_mul,mul_comm]
  rw [h,← mul_assoc (u^(_-_)),←pow_add,Nat.sub_add_cancel (hf d hd)]
  ring

theorem vanishes (x : K) (k : ℕ)
    (hr : ∀ i, (R i).eval x = 0)
    (hf : ∀ d ∈ f.support, k ≤ ∑ i ∈ d.support, d i) :
    (X - C x)^k ∣ clear w n R f := by
  unfold clear
  refine dvd_sum fun d hd => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
  refine dvd_trans (pow_dvd_pow _ (hf d hd)) ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hr i)) _

variable [Infinite K]

/-- Cross-multiplication compares two choices of denominator and center.
One extra power clears both sides at zero, even at degree zero. -/
theorem transport (P : K[X])
    (v : K → ι → K) (hr : ∀ u, u ≠ 0 → ∀ i, (R i).eval u = u ^ w i * v u i)
    (agree : ∀ u, u ≠ 0 → P.eval u = u^n * MvPolynomial.eval (v u) f)
    (x : K) (hx : x ≠ 0) (k : ℕ) (h0 : ∀ i, (R i).eval x = 0)
    (hf : ∀ d ∈ f.support, k ≤ ∑ i ∈ d.support, d i) :
    (X - C x)^k ∣ P := by
  let m := (f.support.sup (Finsupp.weight w)) + 1
  have hm : ∀ d ∈ f.support, Finsupp.weight w d ≤ m :=
    fun _ hd => (le_sup hd : _ ≤ f.support.sup (Finsupp.weight w)).trans (Nat.le_succ _)
  have he : X^(m+1) * P = X^(n+1) * clear w m R f := by
    apply Polynomial.funext
    intro u
    rw [eval_mul, eval_mul, eval_pow, eval_pow, eval_X]
    by_cases hu : u = 0
    · simp [hu]
    rw [agree u hu,eval_clear w m R f hm u (v u) (hr u hu),pow_succ,pow_succ u n]
    ring
  have cop : IsCoprime (X - C x) (X : K[X]) := by
    simpa using isCoprime_X_sub_C_of_isUnit_sub
      (show IsUnit (x - (0:K)) by simpa using hx)
  apply (IsCoprime.pow cop (n:=m+1)).dvd_of_dvd_mul_left
  rw [he]
  exact dvd_mul_of_dvd_right (vanishes w m R f x k h0 hf) _

omit [Infinite K] in
theorem count {M k : ℕ} (a : Fin (M+1) → K) (ha : Function.Injective a)
    (P : K[X]) (small : P.natDegree < (M+1)*k)
    (roots : ∀ j, (X - C (a j))^k ∣ P) : P = 0 := by
  let g := fun j => (X - C (a j))^k
  have h : (∏ j, g j) ∣ P := by
    apply prod_dvd_of_coprime _ (fun j _ => roots j)
    intro i _ j _ ne
    exact IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ha.ne ne))))
  by_contra e
  have d := natDegree_le_of_dvd h e
  rw [natDegree_prod _ _ (by intro j _;exact pow_ne_zero _ (X_sub_C_ne_zero _))] at d
  simp only [g,natDegree_pow,natDegree_X_sub_C,mul_one,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at d
  exact small.not_ge d

end ErdosWoods.Three.Bridge.Curve
