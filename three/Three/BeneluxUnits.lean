import Three.BeneluxCubic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduction of norm-one elements

A high power of the positive real root makes all three coefficients
positive. On positive triples the inverse multiplication by θ decreases
the weighted sum 3a + 4b + 5c unless the triple is already the identity.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cubic

private theorem reduced (x : R) (N1 : N x = 1)
    (ha : 0 ≤ x.a) (hb : 0 ≤ x.b) (hc : 0 ≤ x.c) :
    ∃ m : ℕ, x = T^m := by
  by_cases h : x.a ≤ x.b
  · let y : R := ⟨x.b-x.a,x.c,x.a⟩
    have e : x = T*y := by rw [T_mul]; ext <;> simp [y]
    have ny : N y = 1 := by rw [←norm_T,←e,N1]
    have any : 0 < x.a ∨ 0 < x.b ∨ 0 < x.c := by
      by_contra! hh
      simp [N,show x.a = 0 by omega,show x.b = 0 by omega,show x.c = 0 by omega] at N1
    obtain ⟨m,hm⟩ := reduced y ny (sub_nonneg.mpr h) hc ha
    exact ⟨m+1,by rw [e,hm,pow_succ']⟩
  have H : 0 < x.a-x.b := by omega
  let d := x.a-x.b
  have ed : x.a = x.b + d := by unfold d; omega
  have hd : 1 ≤ d := H
  have n : 0 ≤ x.b^3-x.b^2*x.c+x.c^3 := by
    rcases le_total x.c x.b with l|l
    · nlinarith [pow_nonneg hc 3,mul_nonneg (sq_nonneg x.b) (sub_nonneg.mpr l)]
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr (pow_le_pow_left₀ hb l 2))]
  have key : 1 = d^3 + (x.b^3-x.b^2*x.c+x.c^3) +
      (2*x.b^2*d + x.b*d*x.c + d*x.c^2) + (3*x.b+2*x.c)*d^2 := by
    rw [←N1]; unfold N; rw [ed]; ring
  have hpos : 0 ≤ 2*x.b^2*d + x.b*d*x.c + d*x.c^2 := by positivity
  have hsum : 3*x.b+2*x.c ≤ (3*x.b+2*x.c)*d^2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd)
  have h1 : d ≤ d^3 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 3 by decide)
  exact ⟨0,by rw [pow_zero]; ext <;> simp only [oa,ob,oc] <;> omega⟩
termination_by (3*x.a+4*x.b+5*x.c).toNat
decreasing_by omega

private def valR (r : ℝ) (x : R) : ℝ := x.a + r*x.b + r^2*x.c

private theorem norm_form (r : ℝ) (er : r^3 = r+1) (x : R) :
    4*(N x : ℝ) = valR r x * ((2*x.a-r*x.b+(2-r^2)*x.c)^2 +
      (3*r^2-4)*(x.b-r*x.c)^2) := by
  have e4 : r^4 = r^2+r := by rw [pow_succ,er]; ring
  have e6 : r^6 = r^2+2*r+1 := by rw [show 6=3+3 by decide,pow_add,er]; ring
  unfold valR N
  push_cast
  ring_nf
  simp only [er,e4,e6]
  ring

private theorem large (r : ℝ) (hr : 13/10 ≤ r) (hr' : r ≤ 4/3) (er : r^3 = r+1)
    (x : R) (N1 : N x = 1) (big : 100 < valR r x) :
    0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c := by
  let u := 2*(x.a:ℝ)-r*x.b+(2-r^2)*x.c
  let v := (x.b:ℝ)-r*x.c
  have he := norm_form r er x
  rw [N1, Int.cast_one, mul_one] at he
  have coef : 1 ≤ 3*r^2-4 := by nlinarith
  have small : u^2+v^2 < 1 := by
    have bnd : u^2+(3*r^2-4)*v^2 < 1 := by
      by_contra! he'
      have := mul_le_mul_of_nonneg_left he' (show 0 ≤ valR r x by linarith)
      change 4 = valR r x * (u^2 + (3*r^2-4)*v^2) at he
      linarith
    nlinarith only [bnd,mul_le_mul_of_nonneg_right coef (sq_nonneg v)]
  have u1 : -1 < u ∧ u < 1 := by constructor <;> nlinarith [sq_nonneg v]
  have v1 : -1 < v ∧ v < 1 := by constructor <;> nlinarith [sq_nonneg u]
  have rb : -2 < r*v ∧ r*v < 2 := by
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left v1.1.le (show 0 ≤ r by linarith),
      mul_le_mul_of_nonneg_left v1.2.le (show 0 ≤ r by linarith)]
  have eq : (6*r^2-2)*x.c = 2*valR r x-u-3*r*v := by unfold u v valR; ring
  have c : 5 < (x.c:ℝ) := by
    by_contra! h
    nlinarith only [eq,u1.2,rb.2,big,
      mul_le_mul_of_nonneg_left h (show 0 ≤ 6*r^2-2 by linarith),pow_le_pow_left₀
        (by linarith : 0 ≤ r) hr' 2]
  have b : 0 < (x.b:ℝ) := by
    unfold v at v1
    nlinarith [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ (x.c:ℝ))]
  have a : 0 < (x.a:ℝ) := by
    have ea : 2*(x.a:ℝ) = u + r*v + (2*r^2-2)*x.c := by unfold u v; ring
    nlinarith only [ea,u1.1,rb.1,c,mul_le_mul_of_nonneg_left c.le
      (show 0 ≤ 2*r^2-2 by linarith),coef]
  exact ⟨by exact_mod_cast a.le,by exact_mod_cast b.le,by exact_mod_cast
      (show 0 ≤ (x.c:ℝ) by linarith)⟩

theorem units (x : R) (N1 : N x = 1) : ∃ n m : ℕ, T^n*x = T^m := by
  obtain ⟨r,⟨hr,hr'⟩,er⟩ := intermediate_value_Icc
    (show (13:ℝ)/10 ≤ 4/3 by norm_num) (f:=fun r => r^3-r)
    ((continuous_id.pow 3).sub continuous_id).continuousOn
    (show (1:ℝ) ∈ Set.Icc ((13/10)^3-13/10) ((4/3)^3-4/3) by constructor <;> norm_num)
  have er' : r^3 = r + 1 := by linarith
  have vx : 0 < valR r x := by
    have he := norm_form r er' x
    rw [N1, Int.cast_one,mul_one] at he
    by_contra! h
    have coef : 0 ≤ 3*r^2-4 := by nlinarith
    exact (by norm_num : ¬(4:ℝ) ≤ 0) (he ▸ mul_nonpos_of_nonpos_of_nonneg h (by positivity))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (100/valR r x) (show 1 < r by linarith)
  have e : valR r (T^n*x) = r^n * valR r x := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc, ← ih, T_mul]
      unfold valR
      push_cast
      ring_nf
      rw [er']
      ring
  have en : N (T^n*x) = 1 := by
    clear e hn
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc,norm_T,ih]
  obtain ⟨a,b,c⟩ := large r hr hr' er' (T^n*x) en (by rw [e]; exact (div_lt_iff₀ vx).mp hn)
  exact ⟨n,reduced _ en a b c⟩

end ErdosWoods.Three.Benelux.Cubic
