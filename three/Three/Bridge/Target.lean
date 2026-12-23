import Three.Bridge.GraphMap
import Mathlib.Data.Int.ModEq

/-!
# Lifting the rational target

The unreduced numerators and denominator exponents describe the
target before the auxiliary prime p is chosen. A single Bézout
coefficient gives the lift of every parameter modulo p².
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open Blocks (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

open Blocks.Data ErdosWoods.Three.Witt
open Blocks (Data level weight)
variable {N q : ℕ} {t : ℤ}


def num (a : Data N) (q : ℕ) : Axis → ℤ
  | .x i => a.B i
  | .s => 1
  | .y => N
  | .T => a.tNum q
  | .V => a.vNum q
  | .W => a.U
  | .r | .v => 0

def den (a : Data N) (q : ℕ) : Axis → ℕ
  | .x i => a.exponent q i
  | .s | .V => level q N
  | .y => 55*level q N
  | .T | .W => a.mass q
  | .r | .v => 0

def special (a : Data N) (q : ℕ) (t : ℤ) (i : Axis) : ℤ :=
  num a q i * t^(den a q i)

def Inverse (q p : ℕ) (t : ℤ) : Prop := (q:ℤ)*t ≡ 1 [ZMOD (p:ℤ)^2]

theorem has_inverse (avoid : ¬p ∣ q) : ∃ t, Inverse q p t := by
  have h := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr avoid).symm.pow_right 2
  have hh := Nat.gcd_eq_gcd_ab q (p^2)
  rw [h.gcd_eq_one,Nat.cast_one,Nat.cast_pow] at hh
  exact ⟨_,Int.modEq_iff_dvd.mpr ⟨Nat.gcdB q (p^2),
    (sub_eq_iff_eq_add.mpr (hh.trans (add_comm _ _)))⟩⟩

omit [Fact p.Prime] in
theorem lift_mod (a : Data N) (ht : Inverse q p t) (i : Axis) :
    (q:ℤ)^den a q i * special a q t i ≡ num a q i [ZMOD (p:ℤ)^2] := by
  have h := Int.ModEq.mul_left (num a q i) (Int.ModEq.pow (den a q i) ht)
  rw [one_pow,mul_one,mul_pow] at h
  rw [special,mul_left_comm]
  exact h

variable [CharP K p]

omit [Fact p.Prime] in
theorem cast_inverse (ht : Inverse q p t) : (q:K) * (t:K) = 1 := by
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp ht
  have h := congrArg (Int.cast : ℤ → K) hc
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,Int.cast_pow,
    CharP.cast_eq_zero K p,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem low_s (a : Data N) (ht : Inverse q p t) :
    lo (lift p K (special a q t) .s) ≠ 0 := by
  have nz := right_ne_zero_of_mul_eq_one (cast_inverse (K:=K) ht)
  simp only [lift,map_intCast]
  simp only [special,num,den,one_mul,Int.cast_pow]
  exact pow_ne_zero _ nz

omit [CharP K p] in
theorem ratio (a : Data N) (q : ℕ) (t : ℤ) :
    lo (lift p K (special a q t) .y) = lo (lift p K (special a q t) .s)^55 * (N:K) := by
  simp only [lift,map_intCast]
  simp only [special,num,den,one_mul,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,← pow_mul]
  rw [Nat.mul_comm 55,mul_comm]

omit [CharP K p] in
theorem r_zero (a : Data N) (q : ℕ) (t : ℤ) : lift p K (special a q t) .r = 0 := by
  simp [lift,special,num]

omit [CharP K p] in
theorem v_zero (a : Data N) (q : ℕ) (t : ℤ) : lift p K (special a q t) .v = 0 := by
  simp [lift,special,num]

end ErdosWoods.Three.Bridge
