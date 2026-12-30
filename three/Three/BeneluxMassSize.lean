import Three.BeneluxMassRoot

/-! # Quantitative form of the twenty-seventh-power obstruction -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1500

namespace ErdosWoods.Three.Benelux.Dividing.Nine.Mass

private theorem size {A H X k z : ℤ} (ap : 129≤A) (xp : 1000≤X) (hp : 0<H) (ak : k%2=1)
    (ht : (A+8)^15 < 2^30*X^4)
    (small : |k| * X^2 < H^2*A^14)
    (eq : z^2=H^2*(A^14+16*A^13)-8*k) :
    X < 2^175 * H^8 := by
  have pa : 0<A := by omega
  have px : 0<X := by omega
  have ax : A<X^2 := by
    by_contra! bad
    have a := pow_le_pow_left₀ (show 0≤X^2 by positivity) (show X^2≤A+8 by omega) 15
    have b := pow_le_pow_left₀ (by decide : (0:ℤ)≤1000) xp 26
    linarith only [a,ht,mul_le_mul_of_nonneg_right b (show 0≤X^4 by positivity),pow_pos px 4]
  have b : |k|≤H^2*A^13 := by
    apply le_of_mul_le_mul_right _ pa
    linarith only [small,mul_le_mul_of_nonneg_left ax.le (abs_nonneg k)]
  have goal : X^2 < (2^175 * H^8)^2 := by
    rcases root_gap ap hp ak b eq with a|a
    · have l : 1≤|k| := by
        rcases le_total k 0 with h|h
        · rw [abs_of_nonpos h]; omega
        · rw [abs_of_nonneg h]; omega
      have p := pow_le_pow_left₀ pa.le a.le 14
      linarith only [small,mul_le_mul_of_nonneg_left p (sq_nonneg H),
        mul_le_mul_of_nonneg_right l (sq_nonneg X)]
    have low : X^2 < 16*H*A^7 := by
      apply lt_of_mul_lt_mul_right _ (show 0≤H*A^7 by positivity)
      linarith only [mul_lt_mul_of_pos_right a (show 0<X^2 by positivity),small]
    have h := pow_lt_pow_left₀ low (sq_nonneg _) (by decide : 15≠0)
    have u := pow_le_pow_left₀ (show 0≤A by omega) (show A≤A+8 by omega) 15
    have t := pow_le_pow_left₀ (show 0≤A^15 by positivity) (u.trans ht.le) 7
    have short : X^2 < 2^270 * H^15 := by
      apply lt_of_mul_lt_mul_right _ (show 0≤X^28 by positivity)
      linarith only [h,mul_le_mul_of_nonneg_left t (show 0≤H^15 by positivity)]
    have h₁ := mul_le_mul_of_nonneg_right (show 1≤H by omega) (show 0≤H^15 by positivity)
    linarith only [short,h₁,pow_pos hp 15]
  by_contra! bad
  exact goal.not_ge (pow_le_pow_left₀ (by positivity) bad 2)

theorem lower {A H X V s : ℤ} (ap : 129≤A) (xp : 1000≤X) (hp : 0<H)
    (oa : A%2=1) (oh : H%2=1) (_vp : 0<V)
    (ht : (A+8)^15 < 2^30*X^4) (low : 4*X^4≤(A+8)*V)
    (v : 2*V=2+s*(X^2-1)) (e : (2*X^2+2-s)^2=A*V)
    (dvd : V ∣ H^4*A^27) :
    X < 2^175 * H^8 := by
  have pa : 0<A := by omega
  have px : 0<X := by omega
  have d : (2*X^2+2-s)^2 ∣ (H^2*A^14)^2 := by
    rw [e,show (H^2*A^14)^2=A*(H^4*A^27) by ring]
    exact mul_dvd_mul_left _ dvd
  obtain ⟨k,hk⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp d
  have kv : k^2*V=H^4*A^27 := by
    have g := congrArg (fun u : ℤ => u^2) hk
    rw [mul_pow (2*X^2+2-s),e] at g
    apply mul_left_cancel₀ pa.ne'
    linarith only [g]
  have ak : k%2=1 := by
    have p {b : ℤ} (o : b%2=1) (n : ℕ) : b^n%2=1 := by
      induction n with
      | zero => rw [pow_zero];decide
      | succ n ih => rw [pow_succ,Int.mul_emod,o,ih];decide
    have h : H^2*A^14%2=1 := by rw [Int.mul_emod,p oh,p oa];decide
    rw [hk,Int.mul_emod] at h
    by_contra! bad
    rw [show k%2=0 by omega,mul_zero] at h
    contradiction
  have small : |k| * X^2 < H^2*A^14 := by
    by_contra! bad
    have p := pow_le_pow_left₀ (by positivity) bad 2
    rw [mul_pow |k|,sq_abs] at p
    have c := mul_lt_mul_of_pos_right (show A+8<4*A by omega)
      (show 0<H^4*A^27 by positivity)
    linarith only [p,c,mul_le_mul_of_nonneg_left low (sq_nonneg k),
      congrArg (fun t : ℤ => (A+8)*t) kv]
  have id : (4*k*X^2-H^2*A^14)^2=(H*A^7)^2*(H^2*(A^14+16*A^13)-8*k) := by
    linarith only [congrArg (fun a : ℤ => 8*k^2*a) v,
      congrArg (fun a : ℤ => 8*k*(X^2-1)*a) hk,kv]
  have dv : (H*A^7)^2∣(4*k*X^2-H^2*A^14)^2 := by rw [id];exact dvd_mul_right _ _
  obtain ⟨z,hz⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  apply size (z:=z) ap xp hp ak ht small
  rw [hz,mul_pow] at id
  exact mul_left_cancel₀ (by positivity : (H*A^7)^2≠0) id

#print axioms lower
end ErdosWoods.Three.Benelux.Dividing.Nine.Mass
