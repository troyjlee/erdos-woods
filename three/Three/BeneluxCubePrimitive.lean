import Three.BeneluxCubeWeights
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A primitive giving the one-sided cubic approximation

Between the cube roots of A and B the derivative is
t · ((B−t³)(t³−A)/t³)^n. The powers in the primitive are never zero,
so integration term by term introduces no logarithm.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Cube
open Finset
noncomputable section

private def power (n i j : ℕ) : ℤ := 3*i+3*j+2-3*n
private def coef (n i : ℕ) (B : ℝ) : ℝ := (-1)^i * B^(n-i) * n.choose i

private def term (n i j : ℕ) (A B t : ℝ) : ℝ :=
  ((-1:ℝ)^n * coef n i B * coef n j A / power n i j) * t^(power n i j)

def prim (n : ℕ) (A B t : ℝ) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), term n i j A B t

theorem symmetry (n : ℕ) (A B t : ℝ) : prim n A B t = prim n B A t := by
  unfold prim
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [term,term,show power n j i=power n i j by unfold power;omega]
  ring

private theorem pow_expand {t : ℝ} (ht : 0 < t) (n i j : ℕ) :
    t^(power n i j-1) = t * (t^3)^i * (t^3)^j / (t^3)^n := by
  rw [show power n i j - 1 = 1 + (3:ℤ)*i + 3*j - 3*n by unfold power;omega,
    zpow_sub₀ ht.ne',zpow_add₀ ht.ne',zpow_add₀ ht.ne',zpow_one,
    zpow_mul,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,zpow_natCast]
  norm_num

private theorem term_deriv (n i j : ℕ) (A B : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (term n i j A B)
      ((t*(-1)^n/(t^3)^n)*(coef n i B*(t^3)^i)*(coef n j A*(t^3)^j)) t := by
  have h : (power n i j:ℝ) ≠ 0 := by
    exact_mod_cast (by unfold power;omega : power n i j ≠ 0)
  have e := (hasDerivAt_zpow (power n i j) t (.inl ht.ne')).const_mul
    ((-1:ℝ)^n * coef n i B * coef n j A / power n i j)
  rw [pow_expand ht,←mul_assoc,div_mul_cancel₀ _ h] at e
  convert e using 1
  · rfl
  ring

private theorem expansion (n : ℕ) (B t : ℝ) :
    ∑ i ∈ range (n+1), coef n i B * (t^3)^i = (B-t^3)^n := by
  rw [sub_eq_add_neg,add_comm B,add_pow]
  apply sum_congr rfl
  intro i _
  rw [show -(t^3)=(-1:ℝ)*t^3 by ring,mul_pow,coef]
  ring

theorem derivative (n : ℕ) (A B : ℝ) {t : ℝ} (ht : 0<t) :
    HasDerivAt (prim n A B) (t*((B-t^3)*(t^3-A)/t^3)^n) t := by
  have h := HasDerivAt.fun_sum (u:=range (n+1)) (fun i _ =>
    HasDerivAt.fun_sum (u:=range (n+1)) (fun j _ => term_deriv n i j A B ht))
  simp only [←mul_sum,←sum_mul,expansion] at h
  convert h using 1
  · rfl
  rw [show t^3-A=(-1:ℝ)*(A-t^3) by ring,div_pow,mul_pow,mul_pow]
  ring

private theorem term_left (n i j : ℕ) (hj : j ≤ n) (B : ℝ) {t : ℝ} (ht : 0<t) :
    t*term n i (n-j) (t^3) B t =
      (n.choose i:ℝ)*(-1)^i*(t^3)^(i+1)*B^(n-i) *
        ((n.choose j:ℝ)*((-1)^j/(3*i+2-3*j))) := by
  have e : power n i (n-j) = 3*((i:ℤ)+1)-3*j-1 := by
    unfold power
    rw [Int.natCast_sub hj]
    ring
  have E : (power n i (n-j):ℝ)=3*i+2-3*j := by
    rw [e]
    push_cast
    ring
  have f : (-1:ℝ)^n*(-1)^(n-j)=(-1)^j := by
    have u : (-1:ℝ)^n=(-1)^j*(-1)^(n-j) := by rw [←pow_add,Nat.add_sub_of_le hj]
    rw [u,mul_assoc,←mul_pow]
    norm_num
  have g : t*t^(power n i (n-j))*(t^3)^j=(t^3)^(i+1) := by
    have key : t^(power n i (n-j))=(t^3)^(i+1)/(t^3)^j/t := by
      rw [e,zpow_sub₀ ht.ne',zpow_sub₀ ht.ne',zpow_one,zpow_mul,zpow_mul]
      rw [←Int.natCast_succ,zpow_natCast,zpow_natCast]
      norm_num
    rw [key]
    field_simp
  rw [term,coef,coef,E,Nat.choose_symm hj,Nat.sub_sub_self hj]
  rw [←g,←f]
  ring

theorem left (n : ℕ) (B : ℝ) {t : ℝ} (ht : 0<t) :
    t*prim n (t^3) B t = aux n (t^3) B := by
  rw [prim,aux,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,←sum_range_reflect,weight,diff]
  simp only [Nat.add_sub_cancel]
  rw [←mul_assoc,mul_right_comm _ (∑ j ∈ _, _),mul_right_comm _ (∑ j ∈ _, _),mul_sum]
  apply sum_congr rfl
  intro j hj
  exact term_left n i j (Nat.le_of_lt_succ (mem_range.mp hj)) B ht

/-- A single intermediate point gives the exact error. -/
theorem error (n : ℕ) {a b : ℝ} (ha : 0<a) (lt : a<b) :
    ∃ t : ℝ, a < t ∧ t < b ∧
    aux n (b^3) (a^3) - b/a*aux n (a^3) (b^3) =
      b*(b-a)*t*((b^3-t^3)*(t^3-a^3)/t^3)^n := by
  have cont : ContinuousOn (prim n (a^3) (b^3)) (Set.Icc a b) := fun t ht =>
    (derivative n (a^3) (b^3) (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope _ _ lt cont (fun x hx =>
    derivative n (a^3) (b^3) (ha.trans hx.1))
  have e := (eq_div_iff (sub_pos.mpr lt).ne').mp eq
  refine ⟨t,ht.1,ht.2,?_⟩
  rw [←left n _ (ha.trans lt),symmetry n (b^3),←left n _ ha,←mul_assoc (b/a),
    div_mul_cancel₀ _ ha.ne']
  linarith only [congrArg (fun y => b*y) e]

#print axioms error
end
end ErdosWoods.Three.Benelux.Cube
