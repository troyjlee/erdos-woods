import Three.BeneluxVietaSequence

/-!
# Factorizations of successive terms on the zero orbit

Write a = Uₙ and b = Uₙ₊₁. At an even step the value of N is
z³a⁴, and the non-shared factor of either coordinate is 1 modulo z.
At an odd step N = z(b−a)⁴. In this case a covered coordinate forces
the prime support of a or b to be contained in that of z.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

theorem orbit_even (z : ℤ) (n : ℕ) :
    let a := U z n
    let b := U z (n+1)
    orbit z (2*n) = z*a*(b-(z+1)*a) ∧
      orbit z (2*n+1) = -z*a*(b-a) := by
  induction n with
  | zero => simp [orbit,U]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Nat.mul_succ,orbit.eq_3 z (2*n+1),orbit.eq_3 z (2*n),ih.1,ih.2,U.eq_3 z n]
    unfold other
    constructor
    · linear_combination -z * U.pell z n
    · linear_combination (z+1)*z * U.pell z n

theorem orbit_odd (z : ℤ) (n : ℕ) :
    let a := U z n
    let b := U z (n+1)
    orbit z (2*n+1) = -z*a*(b-a) ∧
      orbit z (2*n+2) = z*b*(b-a) := by
  dsimp only
  refine ⟨(orbit_even z n).2,?_⟩
  have h := (orbit_even z (n+1)).1
  rw [Nat.mul_succ,U.eq_3 z n] at h
  rw [h]; ring

theorem norm_even (z : ℤ) (n : ℕ) :
    N (orbit z (2*n)) (orbit z (2*n+1)) = z^3*U z n^4 := by
  rw [(orbit_even z n).1,(orbit_even z n).2]
  unfold N
  linear_combination z^2*(U z n)^2 * U.pell z n

theorem norm_odd (z : ℤ) (n : ℕ) :
    N (orbit z (2*n+1)) (orbit z (2*n+2)) = z*(U z (n+1)-U z n)^4 := by
  rw [(orbit_odd z n).1,(orbit_odd z n).2]
  unfold N
  linear_combination -z*(U z (n+1)-U z n)^2 * U.pell z n

theorem apart_U (z : ℤ) (n : ℕ) : Apart (U z n) (U z (n+1)) := by
  intro p hp a b
  refine apart_one _ p hp a ?_
  rw [←U.pell z n]
  exact dvd_sub (dvd_add (dvd_pow a (by decide)) (dvd_pow b (by decide)))
    (dvd_mul_of_dvd_right b _)

private theorem even_unit {z a b d : ℤ} (apart : Apart a b)
    (dv : a ∣ b-d) (res : z ∣ d-1) (cover : Covers d (z^3*a^4)) : d = 1 ∨ d = -1 := by
  apply cover.unit
  intro p hp hd h
  have prime := Nat.prime_iff_prime_int.mp hp
  rcases prime.dvd_mul.mp h with e|e
  · have hz := prime.dvd_of_dvd_pow e
    exact apart_one _ p hp hd (by simpa using dvd_sub hd (hz.trans res))
  · have ha := prime.dvd_of_dvd_pow e
    exact apart p hp ha (by simpa using dvd_add (ha.trans dv) hd)

theorem divide_even {z : ℤ} {n : ℕ} :
    let u := orbit z (2*n)
    let v := orbit z (2*n+1)
    (Covers u (N u v) → u ∣ N u v) ∧ (Covers v (N v u) → v ∣ N v u) := by
  dsimp only
  rw [N_comm (orbit z (2*n+1)), norm_even, (orbit_even z n).1, (orbit_even z n).2]
  have div : z*U z n ∣ z^3*U z n^4 := mul_dvd_mul (dvd_pow_self _ (by decide))
    (dvd_pow_self _ (by decide))
  constructor
  · intro h
    have res : z ∣ (U z (n+1)-(z+1)*U z n)-1 := by
      convert dvd_sub (U.residue z n) (dvd_mul_right z (U z n)) using 1
      ring
    have unit := even_unit (d:=U z (n+1)-(z+1)*U z n) (apart_U z n)
      (by rw [sub_sub_cancel]; exact dvd_mul_left _ _) res
      (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
    rcases unit with eq|eq <;> simpa only [eq,mul_one,mul_neg_one,neg_dvd] using div
  · intro h
    have unit := even_unit (d:=U z (n+1)-U z n) (apart_U z n)
      (by rw [sub_sub_cancel]) (U.residue z n)
      (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
    rcases unit with eq|eq <;> simpa only [eq,neg_mul,mul_one,mul_neg_one,neg_dvd] using div

theorem cover_odd {z : ℤ} {n : ℕ} :
    let u := orbit z (2*n+1)
    let v := orbit z (2*n+2)
    (Covers u (N u v) → Covers (U z n) z) ∧
    (Covers v (N v u) → Covers (U z (n+1)) z) := by
  dsimp only
  rw [N_comm (orbit z (2*n+2)),norm_odd,(orbit_odd z n).1,(orbit_odd z n).2]
  constructor
  · intro h p hp d
    have prime := Nat.prime_iff_prime_int.mp hp
    have hit := h p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
    refine (prime.dvd_mul.mp hit).resolve_right fun e => apart_U z n p hp d ?_
    simpa using dvd_add (prime.dvd_of_dvd_pow e) d
  · intro h p hp d
    have prime := Nat.prime_iff_prime_int.mp hp
    have hit := h p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d _) _)
    refine (prime.dvd_mul.mp hit).resolve_right fun e => apart_U z n p hp ?_ d
    simpa using dvd_sub d (prime.dvd_of_dvd_pow e)

end ErdosWoods.Three.Benelux.Vieta
