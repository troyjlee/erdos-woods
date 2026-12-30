import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A rational approximation for an inverse square root

The finite binomial sum is scaled by 2^d d!. This leaves its final
term odd and every preceding term even. For the error, differentiating
the sum multiplied by the square root leaves just one monomial.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

def num : ℕ → ℤ
  | 0 => 1
  | d+1 => -(2*(d:ℤ)+1)*num d

def den (d : ℕ) : ℕ := 2^d*d.factorial

noncomputable def coef (d : ℕ) : ℝ := num d / (den d:ℝ)

noncomputable def partialSum (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | d+1 => partialSum x d + coef (d+1) * x^(d+1)

theorem odd_num (d : ℕ) : Odd (num d) := by
  induction d with
  | zero => exact ⟨0,by simp [num]⟩
  | succ d ih => exact (show Odd (2*(d:ℤ)+1) from ⟨d,rfl⟩).neg.mul ih

theorem den_pos (d : ℕ) : 0 < den d := Nat.mul_pos (by positivity) (Nat.factorial_pos d)

theorem den_next (d : ℕ) : den (d+1)=2*(d+1)*den d := by
  rw [den,den,pow_succ,Nat.factorial_succ];ring

theorem den_even {d : ℕ} (p : 0<d) : 2∣den d := by
  exact dvd_mul_of_dvd_left (dvd_pow_self 2 p.ne') _

theorem coef_zero : coef 0=1 := by simp [coef,num,den]

theorem coef_eq (d : ℕ) : (den d:ℝ)*coef d=num d := by
  have p : (den d:ℝ)≠0 := by exact_mod_cast (den_pos d).ne'
  rw [coef,mul_div_cancel₀ _ p]

theorem coef_succ (d : ℕ) :
    2*((d:ℝ)+1)*coef (d+1)=-(2*d+1)*coef d := by
  apply mul_left_cancel₀ (show (den d:ℝ)≠0 by exact_mod_cast (den_pos d).ne')
  have h := coef_eq (d+1)
  rw [den_next,num] at h
  push_cast at h
  linear_combination h + (2*(d:ℝ)+1)*coef_eq d

theorem coef_bound (d : ℕ) : |coef d| ≤ 1 := by
  induction d with
  | zero => simp [coef_zero]
  | succ d ih =>
    have a := congrArg (fun x : ℝ => |x|) (coef_succ d)
    rw [abs_mul,abs_mul (-(2*(d:ℝ)+1)),abs_neg,abs_of_pos (by positivity : 0<2*((d:ℝ)+1)),
      abs_of_pos (by positivity : 0<2*(d:ℝ)+1)] at a
    nlinarith only [a, ih, Nat.cast_nonneg (α:=ℝ) d, abs_nonneg (coef (d+1))]

private theorem deriv_aux (d : ℕ) (x : ℝ) :
    ∃ v, HasDerivAt (fun y => partialSum y d) v x ∧
      2*(1+x)*v + partialSum x d = (2*d+1)*coef d*x^d := by
  induction d with
  | zero =>
    refine ⟨0,hasDerivAt_const x 1,?_⟩
    simp [partialSum,coef_zero]
  | succ d ih =>
    obtain ⟨v,p,h⟩ := ih
    have a := p.add (((hasDerivAt_id' x).pow (d+1)).const_mul (coef (d+1)))
    refine ⟨_,a,?_⟩
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,partialSum,pow_succ]
    linear_combination h + x^d*coef_succ d

private theorem deriv_normal (d : ℕ) (x : ℝ) (h : 0<1+x) :
    HasDerivAt (fun y => partialSum y d * Real.sqrt (1+y))
      (((2*d+1)*coef d*x^d)/(2*Real.sqrt (1+x))) x := by
  obtain ⟨v,p,e⟩ := deriv_aux d x
  have q := p.mul (((hasDerivAt_id' x).const_add 1).sqrt h.ne')
  convert q using 1
  have sp := Real.sqrt_pos.mpr h
  field_simp
  rw [Real.sq_sqrt h.le]
  linarith

theorem partial_bound {x : ℝ} (hx : |x|≤1/2) (d : ℕ) :
    |partialSum x d * Real.sqrt (1+x)-1| ≤ (2*d+1)*|x|^(d+1) := by
  let f := fun y : ℝ => partialSum y d * Real.sqrt (1+y)
  let g := fun y : ℝ => (2*d+1)*coef d*y^d/(2*Real.sqrt (1+y))
  let s := Set.Icc (-|x|) |x|
  have hp (y : ℝ) (hy : y∈s) : 0<1+y := by
    linarith [hy.1]
  have hf (y : ℝ) (hy : y∈s) : HasDerivWithinAt f (g y) s y :=
    (deriv_normal _ _ (hp y hy)).hasDerivWithinAt
  have bg (y : ℝ) (hy : y∈s) : ‖g y‖ ≤ (2*d+1)*|x|^d := by
    have p := Real.sqrt_pos.mpr (hp y hy)
    have a : 1≤2*Real.sqrt (1+y) := by
      nlinarith only [hx,hy.1,Real.sq_sqrt (hp y hy).le,p]
    dsimp [g]
    rw [abs_div,abs_of_pos (by positivity : 0<2*Real.sqrt (1+y)),
      abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : 0<2*(d:ℝ)+1)]
    calc
      _ ≤ (2*d+1)*1*|x|^d / 1 := by
        gcongr (_ * ?_) * ?_ ^ d / ?_
        · exact coef_bound d
        · exact abs_le.mpr hy
      _ = _ := by ring
  have a := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf bg (convex_Icc _ _)
    (show (0:ℝ)∈s from ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩)
    (show x∈s from abs_le.mp le_rfl)
  have zero : ∀ k, partialSum 0 k=1 := by
    intro k
    induction k <;> simp_all only [partialSum,zero_pow (Nat.succ_ne_zero _),mul_zero,add_zero]
  simpa only [Real.norm_eq_abs,f,zero,add_zero,Real.sqrt_one,mul_one,sub_zero,pow_succ,mul_assoc]
    using a

#print axioms partial_bound
end ErdosWoods.Three.Benelux.Vieta.Taylor
