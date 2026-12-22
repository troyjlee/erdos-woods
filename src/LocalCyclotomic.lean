import LocalExact
import OrdersFlags

/-!
# The jet of a twelfth root of unity

The square root of three loses at most δ in its first coefficient.
The primitive root is a simple root of Z²−√3 Z+1, whose derivative
is a unit even at the two exceptional primes.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open NumberField OAI.NumberTheory.Beal
variable {p : ℕ} [hp : Fact p.Prime] {a z : PadicAlgCl p}

theorem delta_range (p : ℕ) : 0 ≤ delta p ∧ delta p ≤ 1 := by
  unfold delta
  split_ifs <;> norm_num

theorem trace_jet (h : a^2 = 3) : JBound a 0 (-delta p) := by
  let c : ℝ := if p=3 then 1 else 0
  have h3 : JExact (a^2) c (c-c) := by
    rw [h,sub_self]
    refine ⟨?_,fun j => ?_⟩
    · simpa only [Nat.cast_ofNat] using (VExact.prime (p:=p) Nat.prime_three)
    simpa only [Nat.cast_ofNat] using (JBound.natCast (p:=p) 3).der j
  have h2 := VExact.prime (p:=p) Nat.prime_two
  have ha := h3.of_pow h2
  refine ha.bound.mono ?_ ?_
  · unfold c
    split <;> norm_num
  unfold c delta
  split_ifs <;> norm_num
  omega

theorem root_unit {n : ℕ} (hn : n ≠ 0) (hz : z^n = 1) :
    VExact p z 0 := by
  have he : VExact p (z^n) 0 := by rw [hz]; exact VExact.one
  simpa using he.of_pow hn

theorem root_jet (hz : VExact p z 0) (ha : JBound a 0 (-delta p))
    (he : z*z - a*z = -1) (hd : (2*z-a)^2 = -1) :
    JExact z 0 (-delta p) := by
  have hdet : VExact p (2*z-a) 0 := by
    have h : VExact p ((2*z-a)^2) 0 := by rw [hd]; exact VExact.one.neg
    simpa using h.of_pow (by decide : 2 ≠ 0)
  refine ⟨hz, fun j => ?_⟩
  have J := j.proxy hz.bound
  have hc := (J.mul J).sub ((j.proxy ha.val).mul J)
  rw [he,zero_add] at hc
  have hm := (hc.der_iff (neg_nonpos.mpr (delta_range p).1)).mp
    ((JExact.one.neg.der j).mono (neg_nonpos.mpr (delta_range p).1))
  have h1 := hz.coe.bound.mul (ha.der j)
  rw [zero_add] at h1
  apply hdet.coe.cancel_left
  rw [zero_add,PadicComplex.coe_eq,map_sub,map_mul,map_ofNat]
  apply (hm.add h1).congr
  simp only [PadicComplex.coe_eq]
  ring

theorem unity_jet (hz : JExact z 0 (-delta p)) (i : ℕ) :
    JExact (z^i) 0 (-delta p) := by
  simpa using (show JExact z 0 (0-delta p) by simpa using hz).pow_loss i

variable {t : ℚ} {E : Type*} [Field E] [NumberField E] (r : Radicals t E)
  (ι : E →+* PadicAlgCl p)

theorem z_jet : JExact (ι r.z) 0 (-delta p) := by
  apply root_jet (a:=ι r.trace)
  · apply root_unit (by decide : 12 ≠ 0)
    rw [← map_pow,r.prim.pow_eq_one,map_one]
  · apply trace_jet
    rw [← map_pow,r.trace_sq,map_ofNat]
  · have h : r.z*r.z - r.trace*r.z = -1 := by
      rw [Radicals.trace,add_mul,inv_mul_cancel₀ (r.prim.ne_zero (by decide))]
      ring
    rw [← map_mul,← map_mul,← map_sub,h,map_neg,map_one]
  have h : (2*r.z-r.trace)^2 = -1 := by
    rw [show 2*r.z-r.trace = -(r.z⁻¹-r.z) by unfold Radicals.trace; ring,neg_sq,
      r.determinant_unit]
  simpa only [map_pow,map_mul,map_sub,map_ofNat,map_neg,map_one] using congrArg ι h

include r in
theorem omega_jet {ω : E} (h : ω^12=1) : JExact (ι ω) 0 (-delta p) := by
  obtain ⟨i,_,rfl⟩ := r.prim.eq_pow_of_pow_eq_one h
  rw [map_pow]
  exact unity_jet (z_jet r ι) i

#print axioms omega_jet
end ErdosWoods.Comparison.Orders.Local
