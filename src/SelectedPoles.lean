import SelectedScale
import SelectedArch

/-!
# Orienting a mark at a pole

At a prime of the denominator, use 1/U and swap the split components.
The actual vector changes by the scalar U^(-12i-k). Its negative log
norm is exactly the common valuation of the integral orientation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral

namespace Selected
variable {E : Type*} [Field E]

theorem reciprocal (x : Slot) {t : E} (ht : t ≠ 0) :
    x.reversed t⁻¹ = (t^x.i)⁻¹ * x.direct t := by
  unfold Slot.direct Slot.reversed Slot.evaluate
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [id_eq,pow_sub₀ _ (inv_ne_zero ht) (Nat.le_of_lt_succ (mem_range.mp hr)),
    inv_pow,inv_pow,inv_inv]
  ring

theorem direct_inverse (x : Slot) {t : E} (ht : t ≠ 0) :
    x.direct t⁻¹ = (t^x.i)⁻¹ * x.reversed t := by
  have h := reciprocal x (inv_ne_zero ht)
  rw [inv_inv,inv_pow,inv_inv] at h
  rw [h,inv_mul_cancel_left₀ (pow_ne_zero _ ht)]

theorem row_scale (z c a b : E) :
    row z (c*a) (c*b) = fun i => c * row z a b i := by
  funext i
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [row] <;> ring

variable [NumberField E] {q : Ratio}

theorem ratio_norm (v : FinPlace E) (hq : q.Primitive) :
    v.abv (q.b:E) * v.abv (q.value:E) = v.abv (q.a:E) := by
  rw [← map_mul]
  have h := congrArg (fun x : ℚ => (x:E)) (signed_ratio hq)
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at h
  rw [h]
  split <;> simp

theorem unit_numerator (v : FinPlace E) (hq : q.Primitive) (hd : v.resPrime.val ∣ q.b) :
    v.abv (q.a:E) = 1 :=
  nat_unit v (v.resPrime.property.coprime_iff_not_dvd.mp
    (Nat.Coprime.coprime_dvd_left hd hq.2.2.2.1.symm))

def pole (q : Ratio) (v : FinPlace E) (x : Slot) : ℝ :=
  ((x.i:ℝ)+x.k/12) * (-log (v.abv (q.b:E)))

end Selected

namespace Radicals
open Selected
variable {q : Ratio} {E : Type*} [Field E] [NumberField E] (r : Radicals q.value E)

def localRoot (v : FinPlace E) : E :=
  if v.resPrime.val ∣ q.b then r.U⁻¹ else r.U

def oriented (v : FinPlace E) (x : Slot) : Fin 2 → E :=
  if v.resPrime.val ∣ q.b then row (r.z^x.k)
      (x.reversed ((r.U⁻¹)^12)) ((r.U⁻¹)^x.k * x.direct ((r.U⁻¹)^12))
  else r.mark x

def common (v : FinPlace E) (x : Slot) : ℝ :=
  pole q v x - finiteLog v (r.mark x)

theorem U_ne (hq : q.Primitive) : r.U ≠ 0 := by
  intro h
  have hr := r.root
  rw [h,zero_pow (by decide)] at hr
  exact Rat.cast_ne_zero.mpr (value_ne hq) hr.symm

theorem pole_product (v : FinPlace E) (hq : q.Primitive) (hd : v.resPrime.val ∣ q.b) :
    v.abv (q.b:E) * (v.abv r.U)^12 = 1 := by
  rw [← map_pow,r.root,ratio_norm v hq,unit_numerator v hq hd]

theorem localRoot_integral (v : FinPlace E) (hq : q.Primitive) :
    v.abv (r.localRoot v) ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) zero_le_one
  rw [one_pow]
  unfold localRoot
  split
  · rename_i hd
    rw [map_inv₀ v.abv,inv_pow,← eq_inv_of_mul_eq_one_left (r.pole_product v hq hd)]
    simpa using v.abv_le_one (q.b : 𝓞 E)
  rename_i hd
  have e := ratio_norm v hq
  rw [nat_unit v hd,one_mul] at e
  rw [← map_pow,r.root,e]
  simpa using v.abv_le_one (q.a : 𝓞 E)

theorem oriented_eq (v : FinPlace E) (x : Slot) (hq : q.Primitive)
    (hd : v.resPrime.val ∣ q.b) :
    r.oriented v x = fun i => (r.U^x.a)⁻¹ * r.mark x i := by
  have ht : (q.value:E) ≠ 0 := Rat.cast_ne_zero.mpr (value_ne hq)
  rw [oriented,ite_eq_left hd,mark,← row_scale,inv_pow,r.root,
    reciprocal x ht,direct_inverse x ht,inv_pow,Slot.a,pow_add,pow_mul,r.root]
  have hu := r.U_ne hq
  field_simp

theorem log_pole (v : FinPlace E) (x : Slot) (hq : q.Primitive) (hd : v.resPrime.val ∣ q.b) :
    log (v.abv ((r.U^x.a)⁻¹)) = -pole q v x := by
  have pos := v.abv.pos (r.U_ne hq)
  have h := congrArg Real.log (r.pole_product v hq hd)
  rw [log_mul (v.abv.pos (Nat.cast_ne_zero.mpr hq.2.1.ne')).ne'
    (pow_pos pos _).ne',log_pow,log_one] at h
  rw [pole,map_inv₀ v.abv,map_pow,log_inv,log_pow,Slot.a]
  push_cast at h ⊢
  linear_combination -((x.i:ℝ)+x.k/12)*h

theorem common_oriented (v : FinPlace E) {s : Size} {x : Slot} (hx : x ∈ s.slots)
    (hq : q.Primitive) (small : 2^s.cut*q.a ≤ q.b) :
    r.common v x = -finiteLog v (r.oriented v x) := by
  by_cases hd : v.resPrime.val ∣ q.b
  · rw [common,r.oriented_eq v x hq hd,
      finiteLog_scale v (r.mark_ne hq small hx) (inv_ne_zero (pow_ne_zero _ (r.U_ne hq))),
      r.log_pole v x hq hd]
    ring
  rw [common,oriented,ite_eq_right hd,pole,nat_unit v hd,log_one]
  ring

end Radicals
#print axioms Radicals.common_oriented
end ErdosWoods.Comparison.Orders
