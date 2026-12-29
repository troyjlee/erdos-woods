import Three.Blocks.Binary

/-!
# A reciprocal for the tenth power of the denominator

Dividing by the repeated part still gives two bounded numbers when
the exponent of the quotient is increased tenfold. This makes it
possible to clear ten powers in one use of the unit equation.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Grouped

variable {N q : ℕ} (a : Data N)

def tNum (q : ℕ) := q^(a.mass q + 10*level q N) % a.U
def vNum (q : ℕ) := q^(a.mass q + 10*level q N) / a.U

theorem inverse_identity (q : ℕ) :
    tNum a q + a.U * vNum a q = q^(a.mass q + 10*level q N) := Nat.mod_add_div ..

theorem t_fit (hq : 1 < q) (hn : 2 ≤ N) : tNum a q < q^(a.mass q) :=
  (Nat.mod_lt _ (Nat.pos_of_dvd_of_pos a.dvd (cubic_pos hn))).trans_le (a.repeated_bounds hq).1

theorem v_fit (hq : 1 < q) : vNum a q ≤ q^116 * q^(10*level q N) := by
  apply Nat.div_le_of_le_mul
  rw [pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ (a.repeated_bounds hq).2

variable {R : Type*} [CommRing R]

def T (q : ℕ) (t : R) := (tNum a q:R) * t^(a.mass q)
def V (q : ℕ) (t : R) := (vNum a q:R) * t^(10*level q N)

theorem unit_eq (t : R) (inverse : (q:R) * t = 1) :
    Data.S q N t ^ 10 * T a q t + a.W q t * V a q t = 1 := by
  have z : ((tNum a q:R) + a.U * (vNum a q:R)) = (q:R)^(a.mass q + 10*level q N) := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_pow,inverse_identity]
  have e := congrArg (fun r : R => r * t^(a.mass q + 10*level q N)) z
  simp only [← mul_pow,inverse,one_pow] at e
  rw [pow_add, Nat.mul_comm 10 (level q N), pow_mul] at e
  unfold Blocks.Data.S T Blocks.Data.W V
  rw [Nat.mul_comm 10 (level q N), pow_mul]
  exact Eq.trans (by ring) e

#print axioms unit_eq
end ErdosWoods.Three.Grouped
