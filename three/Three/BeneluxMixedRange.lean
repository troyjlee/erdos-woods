import Three.Benelux
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower growth bound under a crossed fourth-power cap

If one column divides and the other large entry divides the fourth
power of its partner, let D be the exact ratio in the divisible column.
The other large entry divides (D−1)⁴. Its cofactor is at least D−1,
apart from a possible cofactor one which the matching supports exclude.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Divisible

private theorem negsq {n x y : ℕ} (d : n ∣ x+y) : x^2 ≡ y^2 [MOD n] := by
  have e : x^2+x*y ≡ y^2+x*y [MOD n] := by
    rw [show x^2+x*y = (x+y)*x by ring,show y^2+x*y = (x+y)*y by ring]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d x)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d y)).symm
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) e

private theorem unit_four (t : ℕ) : t^4 ≡ 1 [MOD t+1] := by
  have h := (negsq (dvd_refl (t+1))).pow 2
  simpa only [one_pow,←pow_mul] using h

private theorem nonunit {a b t : ℕ} (ha : 0 < a)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (eq : b = a*(t+1)) (ht : 0 < t) : b+1 ≠ t^4 := by
  intro bad
  have big : 1 < t := by
    by_contra! h
    rw [show t = 1 by omega,one_pow] at bad
    have := Nat.mul_pos ha (show 0 < t+1 by omega)
    omega
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
  have ep : 0 < e := by omega
  have fact : a+1 = (1+e)*(1+(1+e)*e) := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 1+e+1)
    nlinarith only [eq,bad]
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd (show 1+(1+e)*e ≠ 1 by
    have := Nat.mul_pos (by omega : 0 < 1+e) ep
    omega)
  rw [fact,bad,Nat.primeFactors_pow _ (by decide)] at right
  have dt : p ∣ 1+e := Nat.dvd_of_mem_primeFactors (right.subset
    (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right dv _,by positivity⟩))
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left dt e)).mpr dv)

private theorem bridge {a b t : ℕ} (ha : 0 < a) (low : a*(t+1) ≤ b)
    (high : b ≤ t^3) : a^3 < b^2 := by
  have lt := high.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self t) (by decide : 3 ≠ 0))
  rw [pow_succ] at lt
  have h := Nat.lt_of_mul_lt_mul_right (low.trans_lt lt)
  calc
    a^3 = a^2*a := pow_succ _ _
    _ < a^2*(t+1)^2 := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = (a*(t+1))^2 := (mul_pow _ _ _).symm
    _ ≤ b^2 := Nat.pow_le_pow_left low _

/-- No close pair has both exact divisibility in one column and a
fourth-power growth cap in the opposite column. -/
theorem crossed_fourth_growth {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (cap : (a ∣ b ∧ b+1 ∣ (a+1)^4) ∨ (a+1 ∣ b+1 ∧ b ∣ a^4)) :
    a^3 < b^2 := by
  rcases cap with ⟨⟨D,e⟩,d⟩|⟨⟨D,e⟩,d⟩
  · have hd : 1 < D := by
      by_contra! h
      have := Nat.mul_le_mul_left a h
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    change b = a*(t+1) at e
    have h : (a+1)*(t+1) ≡ t [MOD b+1] := by
      rw [show (a+1)*(t+1) = t+(b+1) by rw [e]; ring]
      exact Nat.add_mod_right _ _
    have dv := ((h.pow 4).dvd_iff (dvd_refl _)).mp
      (by rw [mul_pow]; exact dvd_mul_of_dvd_left d _)
    obtain ⟨q,hq⟩ := dv
    have ne : q ≠ 1 := by
      intro eq
      rw [eq,mul_one] at hq
      exact nonunit ha right e (by omega) hq.symm
    have qp : 0 < q := Nat.pos_of_dvd_of_pos
      ((dvd_mul_left q _).trans hq.symm.dvd) (Nat.pow_pos (by omega))
    have h1 : b+1 ≡ 1 [MOD t+1] := by rw [e,add_comm (a*(t+1)) 1]; exact Nat.add_mul_mod_self_right _ _ _
    have h2 := (h1.mul_right q).symm.trans (hq ▸ unit_four t)
    rw [one_mul] at h2
    have ql := Nat.le_of_dvd (show 0 < q-1 by omega) ((Nat.modEq_iff_dvd' qp).mp h2.symm)
    apply bridge ha e.ge
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    rw [←pow_succ,hq]
    exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
  · have hd : 1 < D := by
      by_contra! h
      have := Nat.mul_le_mul_left (a+1) h
      omega
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
    have eb : b = a*(t+1)+t := by nlinarith only [e]
    have h : (a*(t+1))^4 ≡ t^4 [MOD b] := by
      simpa only [←pow_mul] using (negsq eb.dvd).pow 2
    obtain ⟨q,hq⟩ := (h.dvd_iff (dvd_refl _)).mp
      (by rw [mul_pow]; exact dvd_mul_of_dvd_left d _)
    have dv : t+1 ∣ t^4+q := by
      rw [hq,show b*q+q=(b+1)*q by ring]
      exact dvd_mul_of_dvd_left (e.symm ▸ dvd_mul_left _ _) _
    have ql := Nat.le_of_dvd (by omega : 0 < 1+q)
      ((((unit_four t).add_right q).dvd_iff (dvd_refl _)).mp dv)
    apply bridge ha (by rw [eb]; omega : a*(t+1) ≤ b)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    rw [←pow_succ,hq]
    exact Nat.mul_le_mul_left _ (by omega)

#print axioms crossed_fourth_growth
end ErdosWoods.Three.Benelux.Divisible
