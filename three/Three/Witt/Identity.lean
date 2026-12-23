import Three.Witt.Ghost
import Three.Orders.Cubic

/-! # The simultaneous pair of cubic generators evaluates to Witt coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Three.Witt
open Finset WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

open Polynomial Orders
open scoped Polynomial.Bivariate

theorem eval₂RingHom_apply (f : R →+* S) (z : S) (P : R[X]) :
    eval₂RingHom f z P = eval₂ f z P := rfl

def intEval (z : R) := eval₂RingHom (Int.castRingHom R) z

theorem evalX (z : R) : intEval z X = z := eval₂_X ..

theorem evalC (z : R) (n : ℕ) : intEval z (C (n:ℤ)) = (n:R) := by
  rw [intEval,eval₂RingHom_apply,eval₂_C,map_natCast]

theorem eval_quotient (p : ℕ) [Fact p.Prime] (z : R) :
    (p:R) * intEval z (Carry.quotient p (Cubic.form ℤ)) =
      (z^p)^3-z^p-(z^3-z)^p := by
  rw [← evalC z,← map_mul,← Carry.quotient_eq,Cubic.form,sub_comp,pow_comp,X_comp]
  simp only [map_sub,map_pow,evalX]

theorem int_natural (z : R) (g : ℤ[X]) (f : R →+* S) :
    f (intEval z g) = intEval (f z) g := by
  have eq : f.comp (Int.castRingHom R) = Int.castRingHom S := by ext n; simp
  rw [intEval,eval₂RingHom_apply,hom_eval₂,eq]
  rfl

theorem cubic_lift [IsDomain R] [CharZero R] (x : WittVector p R) :
    hi (x^3-x) = intEval (lo x) (Carry.quotient p (Cubic.form ℤ)) +
      (3*(lo x^p)^2-1)*hi x + 3*p*lo x^p*(hi x)^2 + (p:R)^2*(hi x)^3 := by
  have g := ghost (x^3-x)
  rw [map_sub,map_pow,ghost,map_sub,map_pow] at g
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p:R) ≠ 0)
  linear_combination -g - eval_quotient p (lo x)

theorem hi_cubic [CharP R p] (x : WittVector p R) :
    hi (x^3-x) = intEval (lo x) (Carry.quotient p (Cubic.form ℤ)) +
      (3*(lo x^p)^2-1)*hi x := by
  have e := congrArg (reduce R) (cubic_lift (up x))
  simp only [← hi_map,← lo_map,int_natural,map_add,map_sub,map_mul,map_pow,map_one,
    map_ofNat,map_natCast,CharP.cast_eq_zero R p,down,zero_mul,mul_zero,
    add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at e
  exact e

theorem hi_pow [CharP R p] (x : WittVector p R) (n : ℕ) :
    hi (x^n) = (n:R)*(lo x^p)^(n-1)*hi x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,hi_mul,ih,map_pow,← pow_mul,Nat.mul_comm n p,pow_mul,
      Nat.succ_sub_one,Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one,pow_succ]
      ring

variable {K : Type*} [Field K]

def pair (f : K →+* R) (z u : R) := eval₂RingHom (eval₂RingHom f z) u

theorem pair_C (f : K →+* R) (z u : R) (a : K[X]) :
    pair f z u (C a) = eval₂RingHom f z a := eval₂_C ..

theorem pair_Y (f : K →+* R) (z u : R) : pair f z u Y = u := eval₂_X ..

theorem first_coord (f : K →+* R) (x : WittVector p R) :
    pair f (lo x) (hi x) (Cubic.first K p) = (lo (x^3-x))^p := by
  rw [Cubic.first,Cubic.form,pair_C]
  simp only [map_pow,map_sub,eval₂RingHom_apply,eval₂_X]

theorem second_coord [CharP R p] (f : K →+* R) (x : WittVector p R) :
    pair f (lo x) (hi x) (Cubic.second K p) = hi (x^3-x) := by
  have eq : f.comp (Int.castRingHom K) = Int.castRingHom R := by ext n; simp
  have ic (g : ℤ[X]) : eval₂RingHom f (lo x) (g.map (Int.castRingHom K)) =
      intEval (lo x) g := by rw [eval₂RingHom_apply,eval₂_map,eq];rfl
  rw [Cubic.second,Cubic.carry,Carry.c,map_add,map_mul,pair_C,pair_Y,pair_C,ic,
    map_pow,Cubic.form,map_sub,derivative_X_pow,derivative_X,map_sub,map_mul,
    eval₂RingHom_apply,eval₂_C,map_natCast,map_one,eval₂RingHom_apply,eval₂_X_pow]
  rw [hi_cubic,← frobenius_def (R:=R) p (↑(3:ℕ) * _ - 1),
    map_sub,map_mul,map_natCast,map_pow,map_one,frobenius_def]
  simp only [Nat.cast_ofNat,Nat.reduceSub,add_comm]

#print axioms first_coord
#print axioms second_coord
end ErdosWoods.Three.Witt
