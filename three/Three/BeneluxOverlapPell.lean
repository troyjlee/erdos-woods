import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.LinearCombination

/-!
# Supported Pell solutions

A positive solution of X² − D Y² = 1 with all primes of Y dividing D
is fundamental. For an odd prime power step of index p, the multiplier
on Y splits into two factors larger than one. Any prime of the multiplier
dividing D must divide p, but p cannot divide both factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace ErdosWoods.Three.Benelux.Overlap
open Pell Pell.Solution₁

variable {d : ℤ}

/-- A support condition that does not require the parameter d to be squarefree. -/
def Supported (a : Solution₁ d) : Prop :=
  ∀ q : ℕ, q.Prime → (q:ℤ) ∣ a.y → (q:ℤ) ∣ d

private theorem prime_factor {n : ℤ} (hn : 1 < n) :
    ∃ p : ℕ, p.Prime ∧ (p:ℤ) ∣ n := by
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show n.natAbs ≠ 1 by omega)
  exact ⟨p,hp,Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)⟩

private theorem avoids (a : Solution₁ d) {q : ℕ} (hq : q.Prime)
    (hd : (q:ℤ) ∣ d) : ¬ (q:ℤ) ∣ a.x := by
  intro bad
  have h : (q:ℤ) ∣ 1 := a.prop ▸
    dvd_sub (dvd_pow bad (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hd (a.y^2))
  exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one h

private theorem y_dvd (a : Solution₁ d) (k : ℕ) : a.y ∣ (a^k).y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, y_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

/-- Linearization of the y-coordinate modulo d times the initial y. -/
private theorem linear (a : Solution₁ d) (n : ℕ) :
    d*a.y ∣ a.x*(a^n).y - n*a.y*(a^n).x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, y_mul, x_mul, Nat.cast_succ]
    convert dvd_sub (dvd_mul_of_dvd_left ih a.x)
      (dvd_mul_right (d*a.y) (((n:ℤ)+1)*a.y*(a^n).y)) using 1
    ring

private theorem factor_dvd_index (a : Solution₁ d) (ay : 0 < a.y) {p : ℕ}
    (hp : p.Prime) (supported : Supported (a^p)) {u : ℤ}
    (big : 1 < u) (div : a.y*u ∣ (a^p).y) : (p:ℤ) ∣ u := by
  obtain ⟨q,hq,qu⟩ := prime_factor big
  have yy : a.y*(q:ℤ) ∣ (a^p).y := (mul_dvd_mul_left _ qu).trans div
  have hd := supported q hq ((dvd_mul_left _ _).trans yy)
  have h := (show a.y*(q:ℤ) ∣ d*a.y by rw [mul_comm d]; exact mul_dvd_mul_left _ hd).trans
    (linear a p)
  have t : a.y*(q:ℤ) ∣ (p:ℤ)*a.y*(a^p).x :=
    (dvd_sub_right (dvd_mul_of_dvd_right yy a.x)).mp h
  rw [mul_comm (p:ℤ),mul_assoc] at t
  have hq' := Nat.prime_iff_prime_int.mp hq
  obtain ⟨w,hw⟩ := t
  rw [mul_assoc a.y] at hw
  have div' : (q:ℤ) ∣ (p:ℤ)*(a^p).x := ⟨w, mul_left_cancel₀ ay.ne' hw⟩
  have qp := (hq'.dvd_or_dvd div').resolve_right
    (avoids (a^p) hq hd)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp qp)
  exact eq ▸ qu

private theorem x_big {a : Solution₁ d} (hd : 0 < d)
    (hx : 0 < a.x) (hy : 0 < a.y) : 1 < a.x := by
  have := a.prop_x
  have pos : 0 < d * a.y^2 := by positivity
  nlinarith

private theorem no_prime_step (a : Solution₁ d) (ax : 1 < a.x) (ay : 0 < a.y)
    {p : ℕ} (hp : p.Prime) (supported : Supported (a^p)) : False := by
  by_cases ht : p = 2
  · subst p
    obtain ⟨q,hq,h⟩ := prime_factor ax
    apply avoids a hq (supported q hq ?_) h
    rw [pow_two, y_mul]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right h _)
  obtain ⟨k,pk⟩ := hp.odd_of_ne_two ht
  have hk : 0 < k := by have := hp.two_le; omega
  let c := a^k
  have cy : 0 < c.y := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact y_pow_succ_pos (by omega : 0 < a.x) ay l
  have cx : 1 < c.x := x_big (d_pos_of_one_lt_x ax) (x_pow_pos (by omega) k) cy
  obtain ⟨h,eq⟩ : a.y ∣ c.y := y_dvd a k
  have pos : 0 < h := pos_of_mul_pos_right (eq ▸ cy : 0 < a.y*h) ay.le
  let m := c.x + h*(a.x-1)
  let n := c.x + h*(a.x+1)
  have fact : (a^p).y = a.y*m*n := by
    rw [pk, pow_succ, Nat.mul_comm 2 k, pow_mul, pow_two]
    change (c*c*a).y = _
    rw [y_mul, y_mul, x_mul, eq]
    unfold m n
    linear_combination -a.y*h^2 * a.prop
  have bm : 1 < m := cx.trans_le (le_add_of_nonneg_right (mul_nonneg pos.le (by omega)))
  have bn : 1 < n := cx.trans_le (le_add_of_nonneg_right (mul_nonneg pos.le (by omega)))
  have u := factor_dvd_index a ay hp supported bm (by rw [fact]; exact dvd_mul_right _ _)
  have v := factor_dvd_index a ay hp supported bn
    (by rw [fact,mul_right_comm]; exact dvd_mul_right _ _)
  have sub : (p:ℤ) ∣ 2*h := by
    rw [show 2*h = n-m by unfold n m; ring]
    exact dvd_sub v u
  have ph := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd sub).resolve_left (by
    intro div
    exact ht ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast div)))
  have pd : (p:ℤ) ∣ d := supported p hp (by
    rw [fact]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right u _) _)
  exact avoids c hp pd ((dvd_add_left (dvd_mul_of_dvd_left ph _)).mp u)

theorem fundamental {a : Solution₁ d} (ax : 1 < a.x) (ay : 0 < a.y)
    (h : Supported a) : IsFundamental a := by
  obtain ⟨b,hb⟩ := IsFundamental.exists_of_not_isSquare
    (d_pos_of_one_lt_x ax) (d_nonsquare_of_one_lt_x ax)
  obtain ⟨n,rfl⟩ := hb.eq_pow_of_nonneg (zero_lt_one.trans ax) ay.le
  by_cases h1 : n = 1
  · simpa [h1]
  obtain ⟨p,hp,j,hj⟩ := Nat.exists_prime_and_dvd h1
  have hn : n ≠ 0 := by intro e; simp [e] at ay
  have hj0 : j ≠ 0 := by intro e; simp [e] at hj; contradiction
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  rw [hj, mul_comm, pow_mul] at h
  have cy := y_pow_succ_pos hb.x_pos hb.2.1 k
  exact (no_prime_step _ (x_big hb.d_pos (x_pow_pos hb.x_pos _) cy) cy hp h).elim

#print axioms fundamental
end ErdosWoods.Three.Benelux.Overlap
