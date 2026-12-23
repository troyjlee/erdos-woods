import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.LinearCombination

/-!
# The first two coordinates of a Witt vector

Computations take place on the actual Mathlib ring. A lift to an
integer polynomial ring permits cancellation of p before reduction.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Three.Witt
open Finset WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

abbrev lo : WittVector p R →+* R := ghostComponent 0
abbrev hi (x : WittVector p R) := x.coeff 1

theorem lo_eq (x : WittVector p R) : lo x = x.coeff 0 := by
  rw [lo,ghostComponent_apply,wittPolynomial_zero,MvPolynomial.aeval_X]

theorem ghost (x : WittVector p R) : ghostComponent 1 x = p * hi x + (lo x)^p := by
  rw [ghostComponent_apply,wittPolynomial_one,map_add,map_mul,map_pow,
    MvPolynomial.aeval_X,MvPolynomial.aeval_X,MvPolynomial.aeval_C,map_natCast,lo_eq]

theorem lo_map (f : R →+* S) (x : WittVector p R) :
    lo (WittVector.map f x) = f (lo x) := by rw [lo_eq,map_coeff,lo_eq]

theorem hi_map (f : R →+* S) (x : WittVector p R) :
    hi (WittVector.map f x) = f (hi x) := map_coeff f x _

theorem hi_zero : hi (0:WittVector p R) = 0 := zero_coeff p R _
theorem hi_one : hi (1:WittVector p R) = 0 := one_coeff_eq_of_pos p R 1 (by decide)

def reduce (R : Type*) [CommRing R] : MvPolynomial R ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) id

def up (x : WittVector p R) : WittVector p (MvPolynomial R ℤ) :=
  WittVector.mk p (fun i => MvPolynomial.X (x.coeff i))

theorem down (x : WittVector p R) : WittVector.map (reduce R) (up x) = x := by
  ext i
  rw [map_coeff,up,coeff_mk,reduce,MvPolynomial.eval₂Hom_X']
  rfl

/-- The integral cross terms with one factor of p removed. -/
def cross (p : ℕ) (x y : R) := ∑ i ∈ Ico 1 p,
  y^i * x^(p-i) * ((p.choose i / p : ℕ) : R)

theorem cross_map (p : ℕ) (f : R →+* S) (x y : R) :
    f (cross p x y) = cross p (f x) (f y) := by
  simp only [cross,map_sum,map_mul,map_pow,map_natCast]

theorem cross_eq (x y : R) : p * cross p x y = (x+y)^p - x^p - y^p := by
  have hp := (Fact.out : p.Prime)
  let T := fun i => y^i * x^(p-i) * (p.choose i:R)
  have a : (x+y)^p = ∑ i ∈ range (p+1), T i := by
    rw [add_comm,add_pow]
  have b : T p = y^p := by simp [T]
  have c : T 0 = x^p := by simp [T]
  have v : (p:R) * cross p x y = ∑ i ∈ Ico 1 p, T i := by
    unfold cross
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have t := mem_Ico.mp hi
    have h := Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) t.2)
    rw [mul_left_comm,← Nat.cast_mul,h]
  rw [v,sum_Ico_eq_sub T hp.one_le,sum_range_one,c,a,sum_range_succ,b]
  ring

theorem add_lift [IsDomain R] [CharZero R] (x y : WittVector p R) :
    hi (x+y) = hi x + hi y - cross p (lo x) (lo y) := by
  have g := ghost (x+y)
  rw [map_add,ghost,ghost,map_add] at g
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:R) ≠ 0)
  rw [mul_sub,cross_eq]
  linear_combination -g

theorem hi_add (x y : WittVector p R) :
    hi (x+y) = hi x + hi y - cross p (lo x) (lo y) := by
  have e := congrArg (reduce R) (add_lift (up x) (up y))
  rwa [← hi_map,map_add,down,down,map_sub,map_add,← hi_map,← hi_map,cross_map,
    ← lo_map,← lo_map,down,down] at e

theorem mul_lift [IsDomain R] [CharZero R] (x y : WittVector p R) :
    hi (x*y) = lo x^p * hi y + lo y^p * hi x + p * hi x * hi y := by
  have g := ghost (x*y)
  rw [map_mul,ghost,ghost,map_mul,mul_pow] at g
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:R) ≠ 0)
  linear_combination -g

theorem hi_mul [CharP R p] (x y : WittVector p R) :
    hi (x*y) = lo x^p * hi y + lo y^p * hi x := by
  have e := congrArg (reduce R) (mul_lift (up x) (up y))
  simp only [← hi_map,← lo_map,map_add,map_mul,map_pow,map_natCast,CharP.cast_eq_zero R p,
    down,zero_mul,add_zero] at e
  exact e

#print axioms hi_add
#print axioms hi_mul
end ErdosWoods.Three.Witt
