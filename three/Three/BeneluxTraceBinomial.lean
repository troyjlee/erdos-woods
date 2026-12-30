import Three.BeneluxTraceUniform
import Mathlib.Data.Nat.Choose.Central

/-!
# Dyadic separation of the orbit approximants

The odd-numerator argument distinguishes the approximation from any
integer. Its *reduced* denominator divides 4^d by the central binomial
formula. Using that second fact replaces a factorial cost by an
exponential cost, including when the stride is one.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

open private alignment from Three.BeneluxTraceSeparation

theorem coef_scaled (d : ℕ) :
    4^d * coef d = (-1:ℝ)^d * (d.centralBinom:ℝ) := by
  induction d with
  | zero => simp [coef_zero]
  | succ d ih =>
    have b : ((d:ℝ)+1)*((d+1).centralBinom:ℝ)=2*(2*d+1)*d.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ d
    apply mul_left_cancel₀ (show (d:ℝ)+1≠0 by positivity)
    rw [pow_succ,pow_succ]
    linear_combination 2 * (4:ℝ)^d * coef_succ d - 2*(2*(d:ℝ)+1)*ih + (-1:ℝ)^d * b

theorem dyadic (z a : ℤ) (s d h : ℕ) :
    ∃ k : ℤ, 4^d * ((approx z a s d h:ℝ) / den d) = k := by
  induction d generalizing h with
  | zero => exact ⟨approx z a s 0 h, by simp [den]⟩
  | succ d ih =>
    obtain ⟨k,f⟩ := ih (h+s)
    refine ⟨4*k+(-1)^(d+1)*((d+1).centralBinom:ℤ)*a^(d+1)*Root.integer z h,?_⟩
    rw [approx_rec,mul_add,←mul_assoc,←mul_assoc,coef_scaled]
    push_cast
    rw [←f,pow_succ (4:ℝ)]
    ring

theorem separate_pow {z a Y : ℤ} {t : ℝ} (e : Root z t) (ev : 4∣z) (sg : a=1 ∨ a= -1)
    {s d h : ℕ} (hs : h<s) (dp : 0<d) (cases : h=0 ∨ 2≤d)
    (high : 5*((d:ℝ)+1)*4^d<t)
    (eq : (Y:ℝ)^2*(1+a*(t⁻¹)^s)=t^(2*(h+s*d))+a*(t⁻¹)^(2*(h+s*d)+s)) : False := by
  have p : 0<(den d:ℝ) := by exact_mod_cast den_pos d
  have u := (abs_sub _ _).trans (add_le_add (approx_bound e sg s d h) (alignment e sg hs eq))
  rw [sub_sub_sub_cancel_right] at u
  obtain ⟨k,g⟩ := dyadic z a s d h
  have q : 0<(4:ℝ)^d := by positivity
  have ne : k ≠ 4^d*|Y| := by
    intro bad
    rw [bad] at g
    push_cast at g
    have v := (div_eq_iff p.ne').mp (mul_left_cancel₀ q.ne' g)
    rw [mul_comm] at v
    apply parity_gap ev sg s d h dp cases |Y|
    exact_mod_cast v
  have l : (1:ℝ) ≤ |(k:ℝ)-4^d*(↑|Y|:ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  have f := mul_le_mul_of_nonneg_left u q.le
  rw [←abs_of_pos q,←abs_mul,abs_of_pos q,mul_sub,g] at f
  have v : (5*((d:ℝ)+1)*4^d)*t⁻¹ < 1 := by
    rw [←div_eq_mul_inv];exact (div_lt_one e.pos).mpr high
  linarith only [l,f,v]
theorem no_factor_pow {z a y : ℤ} {s d h r k : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (hs : h<s) (dp : 0<d) (cases : h=0 ∨ 2≤d)
    (rp : 0<r) (ke : s*k=2*(h+s*d)) (pay : 5*(d+1)*4^d ≤ z.toNat^r)
    (eq : U (traceU z (r*s)-2) (k+1)-a*U (traceU z (r*s)-2) k=y^2) : False := by
  obtain ⟨u,e⟩ := exists_root lo
  have q := e.stride rp
  have up : (z.toNat:ℝ)<u := by
    have t : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0≤z)
    linarith only [t,e.ge]
  have l := pow_lt_pow_left₀ up (by positivity) rp.ne'
  have high : 5*((d:ℝ)+1)*4^d<u^r :=
    lt_of_le_of_lt (by exact_mod_cast pay) l
  apply separate_pow (Y:=y) q (ev.trans (trace_dvd z r)) sign hs dp cases high
  have i := (q.stride (show 0<s by omega)).factor sign k
  rw [trace_compose (show 0<z by omega) rp (by omega : 0<s)] at eq
  have eq' := congrArg (fun x : ℤ => (x:ℝ)) eq
  push_cast at eq'
  rw [eq',←inv_pow (u^r) s,←pow_mul (u^r) s k,←pow_mul ((u^r)⁻¹) s (k+1),ke,Nat.mul_succ,ke] at i
  exact i

theorem no_simple_pow {z a y : ℤ} {d r : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (dp : 0<d) (rp : 0<r) (pay : 5*(d+1)*4^d ≤ z.toNat^r)
    (eq : U (traceU z r-2) (2*d+1)-a*U (traceU z r-2) (2*d)=y^2) : False := by
  exact no_factor_pow (h:=0) (s:=1) (k:=2*d) (y:=y) lo ev sign (by omega) dp (by omega)
    rp (by omega) pay (by simpa using eq)

theorem no_double_pow {z a y : ℤ} {d r : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (dp : 2≤d) (rp : 0<r) (pay : 5*(d+1)*4^d ≤ z.toNat^r)
    (eq : U (traceU z r^2-4) (2*d+1+1)-a*U (traceU z r^2-4) (2*d+1)=y^2) : False := by
  apply no_factor_pow (h:=1) (s:=2) (k:=2*d+1) (y:=y) lo ev sign (by omega) (by omega : 0<d)
    (by omega) rp (by omega) pay
  rw [mul_comm r,trace_double,show traceU z r ^ 2-2-2=traceU z r ^ 2-4 by omega]
  exact eq

#print axioms no_simple_pow
#print axioms no_double_pow
end ErdosWoods.Three.Benelux.Vieta.Taylor
