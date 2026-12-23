import Three.Blocks.Scaling

/-!
# An integral point after an arbitrary change of denominator

This form of the equations of Section 4 works over any commutative
semiring with a specified inverse for q. In particular it can be used
in the rationals and after reduction modulo the square of a prime.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Blocks
open Finset

variable {N q : ℕ} {R : Type*} [CommSemiring R]

def monomial {n : ℕ} (w : Fin n → ℕ) (x : Fin n → R) := ∏ j, (x j)^(w j)

theorem change_base {n : ℕ} (t : R) (w b B : Fin n → ℕ) :
    monomial w (fun j => B j * t^(b j)) =
      ((∏ j, B j ^ w j : ℕ):R) * t^moment w b := by
  simp only [monomial,moment,mul_pow,prod_mul_distrib,Nat.cast_prod,Nat.cast_pow,← pow_mul]
  congr 1
  rw [prod_pow_eq_pow_sum]
  exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)

namespace Data
variable {M : Catalogue} (a : Data N M)

def tNum (q : ℕ) := q^(a.mass q + level q N) % a.U
def vNum (q : ℕ) := q^(a.mass q + level q N) / a.U

theorem inverse_identity (q : ℕ) :
    a.tNum q + a.U * a.vNum q = q^(a.mass q + level q N) := Nat.mod_add_div ..

theorem t_fit (hq : 1 < q) (hn : 2 ≤ N) : a.tNum q < q^(a.mass q) :=
  (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos a.dvd (cubic_pos hn))).trans_le (a.repeated_bounds hq).1

theorem v_fit (hq : 1 < q) : a.vNum q ≤ q^M.budget * q^(level q N) := by
  apply Nat.div_le_of_le_mul
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ (a.repeated_bounds hq).2

def Y (q N : ℕ) (t : R) := (N:R) * t^(55*level q N)
def S (q N : ℕ) (t : R) := t^(level q N)
def X (q : ℕ) (t : R) (i : M.SlotAt) := (a.B i:R) * t^(a.exponent q i)
def T (q : ℕ) (t : R) := (a.tNum q:R) * t^(a.mass q)
def V (q : ℕ) (t : R) := (a.vNum q:R) * t^(level q N)
def W (q : ℕ) (t : R) := (a.U:R) * t^(a.mass q)

theorem primary_eq (hq : 1 < q) (hn : 2 ≤ N) (t : R) :
    Y q N t ^ 3 = Y q N t * S q N t ^ 110 + monomial (M.weight a.row) (a.X q t) := by
  unfold X
  rw [change_base,a.full hq hn]
  change _ = _ + (M.primary a.row a.B:R) * _
  rw [a.prod]
  have e : (N:R)^3 = (N:R) + (cubic N:R) := by
    rw [← Nat.cast_pow,← cubic_eq hn,Nat.cast_add,add_comm]
  simp only [Y,S,mul_pow,← pow_mul,e,add_mul,target]
  rw [mul_assoc (N:R) (t^_),← pow_add]
  rw [show 55*level q N * 3 = 3*(55*level q N) by omega,
    show 55*level q N+level q N*110 = 3*(55*level q N) by omega]

theorem repeated_eq (q : ℕ) (t : R) :
    monomial (fun i => M.weight a.row i - 1) (a.X q t) = a.W q t :=
  change_base t _ _ _

theorem unit_eq (t : R) (inverse : (q:R) * t = 1) :
    S q N t * a.T q t + a.W q t * a.V q t = 1 := by
  have z : ((a.tNum q:R) + a.U * (a.vNum q:R)) = (q:R)^(a.mass q + level q N) := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_pow,a.inverse_identity]
  have e := congrArg (fun r : R => r * t^(a.mass q + level q N)) z
  simp only [← mul_pow,inverse,one_pow] at e
  rw [pow_add] at e
  unfold S T W V
  exact Eq.trans (by ring) e

end Data

#print axioms Data.primary_eq
#print axioms Data.repeated_eq
#print axioms Data.unit_eq
end ErdosWoods.Three.Blocks
