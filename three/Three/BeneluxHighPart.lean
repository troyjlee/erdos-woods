import Mathlib.Data.Nat.Factorization.Basic

/-!
# The full prime powers with at least tenfold growth

The selected part of X contains the whole power of each selected prime.
Its ninth power divides the quotient Y/X, which transfers its square
to the shifted multiplier s−2.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux

/-- The part of X supported on primes whose valuations grow at least tenfold. -/
def highPart (X Y : ℕ) : ℕ :=
  ∏ p ∈ X.primeFactors.filter (fun p => 10*X.factorization p ≤ Y.factorization p),
    p^(X.factorization p)

private def selected (X Y : ℕ) : ℕ →₀ ℕ :=
  X.factorization.filter (fun p => 10*X.factorization p ≤ Y.factorization p)

private theorem selected_le (X Y : ℕ) : selected X Y ≤ X.factorization := by
  intro p
  rw [selected,Finsupp.filter_apply]
  split <;> simp

private theorem highPart_eq (X Y : ℕ) :
    highPart X Y = (selected X Y).prod (· ^ ·) :=
  (Finsupp.prod_filter_index _ _ _).symm

theorem highPart_factorization (X Y p : ℕ) :
    (highPart X Y).factorization p =
      if 10*X.factorization p ≤ Y.factorization p then X.factorization p else 0 := by
  rw [highPart_eq,Nat.factorization_prod_pow_eq_self_of_le_factorization (selected_le X Y)]
  rfl

theorem highPart_dvd (X Y : ℕ) : highPart X Y ∣ X := by
  rw [highPart_eq]
  exact Nat.prod_pow_dvd_of_le_factorization (selected_le X Y)

theorem highPart_pos (X Y : ℕ) : 0 < highPart X Y := by
  apply Nat.pos_of_ne_zero
  exact Finset.prod_ne_zero_iff.mpr fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

variable {X Y p s : ℕ}

theorem highPart_full (hp : p.Prime) (hi : 10*X.factorization p ≤ Y.factorization p) :
    p^(X.factorization p) ∣ highPart X Y := by
  rw [hp.pow_dvd_iff_le_factorization (highPart_pos X Y).ne',highPart_factorization,ite_eq_left hi]

theorem highPart_prime_iff (xp : 0<X) (hp : p.Prime) :
    p ∣ highPart X Y ↔ p ∣ X ∧ 10*X.factorization p ≤ Y.factorization p := by
  constructor
  · intro d
    have pos := hp.factorization_pos_of_dvd (highPart_pos X Y).ne' d
    rw [highPart_factorization] at pos
    exact ⟨d.trans (highPart_dvd X Y),by split at pos <;> omega⟩
  · rintro ⟨dx,hi⟩
    exact (dvd_pow_self p (hp.factorization_pos_of_dvd xp.ne' dx).ne').trans
      (highPart_full hp hi)

theorem highPart_gt_one (xp : 0<X)
    (wit : ∃ p : ℕ, p.Prime ∧ p∣X ∧ 10*X.factorization p ≤ Y.factorization p) :
    1 < highPart X Y := by
  obtain ⟨p,hp,dx,hi⟩ := wit
  exact hp.one_lt.trans_le (Nat.le_of_dvd (highPart_pos X Y)
    ((highPart_prime_iff xp hp).mpr ⟨dx,hi⟩))

theorem highPart_coprime (xp : 0<X) (Y : ℕ) :
    (highPart X Y).Coprime (X / highPart X Y) := by
  apply Nat.coprime_of_dvd
  intro p hp d dc
  have pos := hp.factorization_pos_of_dvd
    (Nat.div_pos (Nat.le_of_dvd xp (highPart_dvd X Y)) (highPart_pos X Y)).ne' dc
  rw [Nat.factorization_div (highPart_dvd X Y),Finsupp.tsub_apply,
    highPart_factorization,ite_eq_left ((highPart_prime_iff xp hp).mp d).2] at pos
  omega

theorem highPart_low (xp : 0<X) (hp : p.Prime) (d : p∣X / highPart X Y) :
    Y.factorization p < 10*X.factorization p := by
  have dx := d.trans (Nat.div_dvd_of_dvd (highPart_dvd X Y))
  by_contra! hi
  have high := (highPart_prime_iff xp hp).mpr ⟨dx,hi⟩
  exact hp.one_lt.ne' ((highPart_coprime xp Y).of_dvd_left high |>.eq_one_of_dvd d)

theorem highPart_ninth (xp : 0<X) (yp : 0<Y) (div : X∣Y) :
    X*highPart X Y^9 ∣ Y := by
  have nz := pow_ne_zero 9 (highPart_pos X Y).ne'
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero xp.ne' nz) yp.ne').mp
  intro p
  have le := (Nat.factorization_le_iff_dvd xp.ne' yp.ne').mpr div p
  rw [Nat.factorization_mul xp.ne' nz,Finsupp.add_apply,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,highPart_factorization]
  split <;> omega

theorem highPart_quotient (xp : 0<X) (yp : 0<Y) (div : X∣Y) :
    highPart X Y^9 ∣ Y/X :=
  (Nat.dvd_div_iff_mul_dvd div).mpr (highPart_ninth xp yp div)

theorem highPart_square (xp : 0<X) (yp : 0<Y) (div : X∣Y)
    (gap : 2*(Y/X)+(s-2)=s*X^2) : highPart X Y^2 ∣ s-2 := by
  have q := (pow_dvd_pow (highPart X Y) (by decide : 2≤9)).trans
    (highPart_quotient xp yp div)
  apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right q 2)).mpr
  rw [gap]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (highPart_dvd X Y) 2) _

#print axioms highPart_gt_one
#print axioms highPart_square

end ErdosWoods.Three.Benelux
