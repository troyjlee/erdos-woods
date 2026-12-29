import Three.BeneluxExterior

/-!
# Removing the two exterior factors at a centre

For X,Y let g = gcd(X,Y). The predecessor and successor can contribute
an extra common divisor L to X³−Y, coprime to Y. Retain the exact
gcd with the quotient after cancelling gL. This keeps *two* layers of
the common part of the centre, not only one.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent
open Reduced Shared

structure Centre (x y L W E : ℕ) : Prop where
  cop : L.Coprime y
  first : x.gcd y * L * W + x = x^3
  second : x.gcd y * L * E + x = y

theorem spread_gcd (x y : ℕ) : (spread x y).gcd y = x.gcd y := by
  have iff (d : ℕ) (dy : d ∣ y) : d ∣ spread x y ↔ d ∣ x := by
    unfold spread
    rcases le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.dvd_sub_iff_right h dy]
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.dvd_sub_iff_left h dy]
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((iff _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ((iff _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))

namespace Centre
variable {x y L W E : ℕ}

theorem identity (c : Centre x y L W E) :
    x.gcd y * L * spread W E = spread (x^3) y := by
  have a := c.first
  have b := c.second
  unfold spread
  rw [mul_add,Nat.mul_sub,Nat.mul_sub]
  omega

theorem exact_gcd (c : Centre x y L W E) :
    (x^3).gcd y = x.gcd y * (spread W E).gcd (high x y) := by
  calc (x^3).gcd y = (spread (x^3) y).gcd y := (spread_gcd _ _).symm
       _ = (L*(x.gcd y*spread W E)).gcd y := by rw [←c.identity]; congr 1; ring
       _ = (x.gcd y*spread W E).gcd y := c.cop.gcd_mul_left_cancel _
       _ = x.gcd y*(spread W E).gcd (high x y) := by rw [←Nat.gcd_mul_left, high_mul]

theorem compression (c : Centre x y L W E) (hx : 0 < x) :
    (high x y).gcd ((x.gcd y)^2) = (high x y).gcd (spread W E) := by
  have eq : (x.gcd y ^ 3).gcd y = (x^3).gcd y := by
    rw [←Nat.pow_gcd_pow,Nat.gcd_assoc,Nat.gcd_comm (y^3) y,
      Nat.gcd_eq_left (dvd_pow_self y (by decide : 3≠0))]
  rw [c.exact_gcd] at eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left y hx)
  rw [Nat.gcd_comm (high x y) (spread W E),←eq,←Nat.gcd_mul_left,
    high_mul,Nat.gcd_comm y,←pow_succ']

private theorem transfer (r d m k : ℕ) :
    r ∣ m*d^k ↔ r ∣ m*(r.gcd d)^k := by
  by_cases h : k=0
  · simp [h]
  rw [←Nat.pow_gcd_pow,←Nat.gcd_mul_left]
  exact ⟨fun t => Nat.dvd_gcd (dvd_mul_of_dvd_right (dvd_pow_self _ h) _) t,
    fun t => t.trans (Nat.gcd_dvd_right _ _)⟩

theorem weighted (c : Centre x y L W E) (hx : 0 < x) (m k : ℕ) :
    y ∣ m*x^(2*k+1) ↔ high x y ∣ m*(spread W E)^k := by
  have eq : m*x^(2*k+1) = x.gcd y * ((m*((x.gcd y)^2)^k)*low x y^(2*k+1)) := by
    calc m*x^(2*k+1) = m*(x.gcd y*low x y)^(2*k+1) := by rw [low_mul]
         _ = _ := by rw [mul_pow, pow_succ, pow_mul]; ring
  have dv : y ∣ m*x^(2*k+1) ↔ high x y ∣ m*((x.gcd y)^2)^k := by
    have p := (primitive hx (dvd_refl (high x y))).pow_right (2*k+1)
    rw [eq]
    conv_lhs => lhs; rw [←high_mul x y]
    exact ⟨fun d => p.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left
      (Nat.gcd_pos_of_pos_left y hx) d),
      fun d => mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left d _)⟩
  rw [dv,transfer (high x y) ((x.gcd y)^2),transfer (high x y) (spread W E), c.compression hx]

theorem rising_dvd (c : Centre x y L W E) (hx : 0 < x) :
    used x y ∣ spread W E := by
  have d : used x y ∣ (high x y).gcd ((x.gcd y)^2) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
      (dvd_pow_self _ (by decide : 2 ≠ 0)))
  rw [c.compression hx] at d
  exact d.trans (Nat.gcd_dvd_right _ _)
end Centre

#print axioms Centre.exact_gcd
#print axioms Centre.compression
#print axioms Centre.weighted
end ErdosWoods.Three.Benelux.Descent
