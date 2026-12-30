import Three.BeneluxTraceStride
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-!
# Every prime of the index divides the discriminant

For odd p dividing the index the descent shows p U(p) is square.
Thus p divides U(p), and over the field of p elements the trace of
the p-th power of the transition matrix agrees with its original trace.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem matrix_power (p : ℕ) (z : ℤ) (k : ℕ) :
    (!![((z+2 : ℤ):ZMod p), -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k =
    !![↑(U z (k+1)), -↑(U z k); ↑(U z k), ↑(U z (k+1)-(z+2)*U z k)] := by
  induction k with
  | zero => simp [Matrix.one_fin_two,U]
  | succ k ih =>
    rw [pow_succ,ih,Matrix.mul_fin_two]
    rw [show k+1+1=k+2 by omega,U.eq_3 z k]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem trace_prime {p : ℕ} (hp : p.Prime) (z : ℤ) :
    traceU z p ≡ z+2 [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have e := ZMod.trace_pow_card (!![((z+2 : ℤ):ZMod p), -1; 1, 0] :
    Matrix (Fin 2) (Fin 2) (ZMod p))
  rw [matrix_power,ZMod.pow_card,Matrix.trace_fin_two,Matrix.trace_fin_two] at e
  simp at e
  rw [Int.modEq_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,traceU]
  push_cast
  linear_combination -e

theorem U.ramified {p : ℕ} (hp : p.Prime) {z : ℤ} (pos : 0<z)
    (cla : IsSquare (p*(U z p).toNat)) : (p:ℤ)∣z ∨ (p:ℤ)∣z+4 := by
  obtain ⟨r,h⟩ := cla
  obtain ⟨u,rfl⟩ := hp.dvd_of_dvd_pow (show p∣r^2 by rw [sq,←h];exact dvd_mul_right _ _)
  have a : p∣(U z p).toNat := by
    refine ⟨u*u,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    rw [h];ring
  have d : (p:ℤ) ∣ U z p := by rw [←U.cast z pos p];exact_mod_cast a
  have c := trace_prime hp z
  have b := (c.sub_right 2).mul ((c.sub_right 2).add_right 4)
  rw [trace_norm,add_sub_cancel_right] at b
  exact (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp
    (b.dvd_iff.mp (dvd_mul_of_dvd_right (dvd_pow d (by decide)) _))

theorem orbit_primes {z X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2)
    {p : ℕ} (hp : p.Prime) (dp : p∣n+1) : (p:ℤ)∣z ∨ (p:ℤ)∣z+4 := by
  by_cases h : p=2
  · left;simpa [h] using even
  exact U.ramified hp pos (orbit_divisor pos even dx eq sq (hp.odd_of_ne_two h) dp)

#print axioms orbit_primes
end ErdosWoods.Three.Benelux.Vieta
