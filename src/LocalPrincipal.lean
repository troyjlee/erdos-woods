import LocalRational
import Mathlib.Tactic.Ring

/-!
# A root close to one

Use the Taylor remainder of (1+X)^n after the linear term. It admits
the formal derivative as a jet proxy to precision 2c whenever X has
valuation at least c. This avoids a choice of p-adic logarithm or a
field of definition of the principal root.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
variable {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p} {c e b : ℝ}

theorem proxy_const (j : Jet p) {x : PadicAlgCl p} (h : JBound x c c) :
    j.Proxy x 0 c := ⟨h.val,by simpa using h.der j⟩

theorem remainder (j : Jet p) (hu : VBound p (u-1) c) (hc : 0 ≤ c) (n : ℕ) :
    j.Proxy (u^(n+1) - 1 - ((n+1:ℕ):PadicAlgCl p)*(u-1))
      (((n+1:ℕ):ℂ_[p]) * ((u:ℂ_[p])^n-1) * j.D (u-1)) (c+c) := by
  induction n with
  | zero => simpa using (Jet.Proxy.zero (j:=j) (a:=c+c))
  | succ n ih =>
    have C := proxy_const j (JBound.natCast (n+1))
    have lin := C.mul (j.proxy hu)
    rw [zero_add,PadicComplex.coe_eq,map_natCast,mul_zero,add_zero] at lin
    have d := (ih.mono (show c ≤ c+c by linarith)).add lin
    rw [sub_add_cancel] at d
    have r := ih.add ((j.proxy hu).mul d)
    convert r using 1
    · push_cast
      ring
    simp only [PadicComplex.coe_eq,map_sub,map_one,map_pow,Nat.cast_succ]
    ring

theorem power_change (j : Jet p) {n : ℕ} (hn : n ≠ 0) (hu : VBound p (u-1) c)
    (hc : 0 ≤ c) (he : e = c + (padicValNat p n:ℝ)) (hd : e-1 ≤ c+c) :
    j.Proxy (u^n-1)
      ((n:ℂ_[p]) * (u:ℂ_[p])^(n-1) * j.D (u-1)) (e-1) := by
  have cn := JExact.natCast (p:=p) hn
  have C := proxy_const j (cn.bound.mono (sub_le_self _ zero_le_one) le_rfl)
  have lin := C.mul (j.proxy hu)
  rw [show (padicValNat p n:ℝ)-1+c = e-1 by linarith,PadicComplex.coe_eq,map_natCast,
    mul_zero,add_zero] at lin
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := ((remainder j hu hc m).mono hd).add lin
  rw [sub_add_cancel] at h
  convert h using 1
  simp only [Nat.succ_sub_one]
  ring

theorem principal {n : ℕ} (hn : n ≠ 0) (hv : VExact p u 0)
    (hu : VBound p (u-1) c) (hc : 0 ≤ c)
    (he : e = c + (padicValNat p n:ℝ)) (hd : e-1 ≤ c+c)
    (h : JBound (u^n-1) e (e-1)) : JBound (u-1) c (c-1) := by
  refine ⟨hu,fun j => ?_⟩
  have d := ((power_change j hn hu hc he hd).der_iff le_rfl).mp (h.der j)
  have unit := hv.coe.pow (n-1)
  have coeff := (VExact.natCast (p:=p) hn).coe.mul unit
  rw [PadicComplex.coe_eq,map_natCast,mul_zero,add_zero] at coeff
  apply coeff.cancel_left
  rw [show (padicValNat p n:ℝ)+(c-1) = e-1 by linarith]
  exact d

#print axioms principal
end ErdosWoods.Comparison.Orders.Local
