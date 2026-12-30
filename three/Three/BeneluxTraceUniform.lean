import Three.BeneluxTraceSeparation

/-!
# Uniform bounds for the two factors at any stride

In each case t is the r-th power of the larger characteristic
root. The obstruction applies to the factors of U(4d+1) at
stride r, and those of U(4d+3) at stride 2r.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

theorem budget {z d g r : ℕ} (lo : 16≤z) (aux : 5*(d+1)≤z^3)
    (cost : 2*d≤z^g) (extra : 3+g*d≤r) : 5*(d+1)*den d ≤ z^r := by
  have dn : den d ≤ (2*d)^d := by
    rw [den,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.factorial_le_pow d)
  calc
    _ ≤ z^3 * (z^g)^d := Nat.mul_le_mul aux (dn.trans (Nat.pow_le_pow_left cost _))
    _ = z^(3+g*d) := by rw [pow_add,pow_mul]
    _ ≤ z^r := Nat.pow_le_pow_right (by omega) extra

theorem no_factor {z a y : ℤ} {s d h r k : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (hs : h<s) (dp : 0<d) (cases : h=0 ∨ 2≤d)
    (rp : 0<r) (ke : s*k=2*(h+s*d)) (pay : 5*(d+1)*den d ≤ z.toNat^r)
    (eq : U (traceU z (r*s)-2) (k+1)-a*U (traceU z (r*s)-2) k=y^2) : False := by
  obtain ⟨u,e⟩ := exists_root lo
  have q := e.stride rp
  have up : (z.toNat:ℝ)<u := by
    have t : (z.toNat:ℝ)=(z:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0≤z)
    linarith only [t,e.ge]
  have l := pow_lt_pow_left₀ up (by positivity) rp.ne'
  have high : 5*((d:ℝ)+1)*den d<u^r :=
    lt_of_le_of_lt (by exact_mod_cast pay) l
  apply separate (Y:=y) q (ev.trans (trace_dvd z r)) sign hs dp cases high
  have i := (q.stride (show 0<s by omega)).factor sign k
  rw [trace_compose (show 0<z by omega) rp (by omega : 0<s)] at eq
  have eq' := congrArg (fun x : ℤ => (x:ℝ)) eq
  push_cast at eq'
  rw [eq',←inv_pow (u^r) s,←pow_mul (u^r) s k,←pow_mul ((u^r)⁻¹) s (k+1),ke,Nat.mul_succ,ke] at i
  exact i

theorem no_simple {z a y : ℤ} {d r : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (dp : 0<d) (rp : 0<r) (pay : 5*(d+1)*den d ≤ z.toNat^r)
    (eq : U (traceU z r-2) (2*d+1)-a*U (traceU z r-2) (2*d)=y^2) : False := by
  exact no_factor (h:=0) (s:=1) (k:=2*d) (y:=y) lo ev sign (by omega) dp (by omega)
    rp (by omega) pay (by simpa using eq)

theorem no_double {z a y : ℤ} {d r : ℕ} (lo : 16≤z) (ev : 4∣z)
    (sign : a=1 ∨ a= -1) (dp : 2≤d) (rp : 0<r) (pay : 5*(d+1)*den d ≤ z.toNat^r)
    (eq : U (traceU z r^2-4) (2*d+1+1)-a*U (traceU z r^2-4) (2*d+1)=y^2) : False := by
  apply no_factor (h:=1) (s:=2) (k:=2*d+1) (y:=y) lo ev sign (by omega) (by omega : 0<d)
    (by omega) rp (by omega) pay
  rw [mul_comm r,trace_double,show traceU z r ^ 2-2-2=traceU z r ^ 2-4 by omega]
  exact eq

#print axioms no_simple
#print axioms no_double
end ErdosWoods.Three.Benelux.Vieta.Taylor
