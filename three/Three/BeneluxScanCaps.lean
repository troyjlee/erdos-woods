import Three.BeneluxScanData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Divisor bounds for the reverse-43 test

The first branch becomes an inequality in a single divisor monomial.
The shorter-height branch also bounds the base times its multiplier.
We may therefore take a small upper bound before computing a row.
-/

set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
namespace ErdosWoods.Three.Benelux.Search43

private theorem root_cap {a d i m n e p q h k : ℕ}
    (ha : 2 ≤ a) (hi : 0 < i) (he : e ≠ 0)
    (hp : p*e ≤ m) (hq : q*e ≤ n) (hk : k ≤ h*e)
    (pay : a^m*d^e*i^n < 2^k) :
    d ≤ (2^h-1)/(a^p*i^q) := by
  have pa : 0 < a := by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < a^p*i^q)).mpr
  apply Nat.le_sub_one_of_lt
  apply (Nat.pow_lt_pow_iff_left he).mp
  calc
    _ = a^(p*e)*d^e*i^(q*e) := by rw [pow_mul,pow_mul,mul_pow,mul_pow]; ac_rfl
    _ ≤ a^m*d^e*i^n := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pa hp)) (Nat.pow_le_pow_right hi hq)
    _ < 2^k := pay
    _ ≤ (2^h)^e := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) hk

private theorem residual {q r m h b : ℕ} (pos : 0 < q)
    (gain : q*r^m < 2^h) (enough : h ≤ b*m) : r < 2^b := by
  by_contra! large
  have t := Nat.pow_le_pow_left large m
  rw [← pow_mul] at t
  exact gain.not_ge ((Nat.pow_le_pow_right (by decide) enough).trans
    (t.trans (Nat.le_mul_of_pos_left _ pos)))

theorem cap_square {A I r D K : ℕ} (ha : 2 ≤ A) (hi : 0 < I) (hd : 0 < D)
    (split : A^42 = r*D) (eq : K=A*r^2*I) (pk : 2^47 ≤ K)
    (save : K*(D*I^42)^8 < 2^710 ∨ (K < 2^193 ∧ D*I^42 < 2^91)) :
    I ≤ 4 ∧ D ≤ squareCap A I := by
  have small : D*I^42 < 2^91 := save.elim
    (fun h => residual (by omega) h (by decide)) And.right
  constructor
  · by_contra! big
    have e := Nat.mul_le_mul hd (Nat.pow_le_pow_left (show 5 ≤ I by omega) 42)
    exact small.not_ge (le_trans (by decide) e)
  unfold squareCap
  rcases save with h | ⟨h,b⟩
  · apply le_max_of_le_left
    apply root_cap (m:=85) (n:=337) (e:=6) (k:=710) ha hi
      (by decide) (by decide) (by decide) (by decide)
    rw [show A^85=A*(A^42)^2 by ring,split]
    rw [eq] at h
    convert h using 1
    ring
  · have pay : (A*I)^85 = K*(D*I^42)^2 := by
      rw [mul_pow,show A^85=A*(A^42)^2 by ring,split,eq]
      ring
    have short : A*I ≤ 21 := by
      apply Nat.le_of_lt_succ
      apply (Nat.pow_lt_pow_iff_left (by decide : 85 ≠ 0)).mp
      rw [pay]
      exact lt_of_le_of_lt (Nat.mul_le_mul h.le (Nat.pow_le_pow_left b.le 2)) (by decide)
    apply le_max_of_le_right
    rw [ite_eq_left (Nat.ble_eq.mpr short)]
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos hi)).mpr (Nat.le_sub_one_of_lt b)

theorem cap_cube {C J t E L : ℕ} (hc : 2 ≤ C) (hj : 0 < J) (he : 0 < E)
    (split : C^42 = t*E) (eq : L=C^2*t^3*J) (pl : 2^114 ≤ L)
    (save : L*(E^2*J^42)^12 < 2^1603 ∨ (L < 2^414 ∧ E^2*J^42 < 2^137)) :
    J ≤ 9 ∧ E ≤ cubeCap C J := by
  have small : E^2*J^42 < 2^137 := save.elim
    (fun h => residual (by omega) h (by decide)) And.right
  constructor
  · by_contra! big
    have e := Nat.mul_le_mul (Nat.pow_le_pow_left he 2)
      (Nat.pow_le_pow_left (show 10 ≤ J by omega) 42)
    exact small.not_ge (le_trans (by decide) e)
  unfold cubeCap
  rcases save with h | ⟨h,b⟩
  · apply le_max_of_le_left
    apply root_cap (m:=128) (n:=505) (e:=21) (k:=1603) hc hj
      (by decide) (by decide) (by decide) (by decide)
    rw [show C^128=C^2*(C^42)^3 by ring,split]
    rw [eq] at h
    convert h using 1
    ring
  · have pay : (C^2*J)^128 = L^2*(E^2*J^42)^3 := by
      rw [mul_pow,show (C^2)^128=C^4*(C^42)^6 by ring,split,eq]
      ring
    have short : C^2*J ≤ 820 := by
      apply Nat.le_of_lt_succ
      apply (Nat.pow_lt_pow_iff_left (by decide : 128 ≠ 0)).mp
      rw [pay]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left h.le 2)
        (Nat.pow_le_pow_left b.le 3)) (by decide)
    apply le_max_of_le_right
    rw [ite_eq_left (Nat.ble_eq.mpr short)]
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hj)).mpr
    apply Nat.le_sub_one_of_lt
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact b.trans_le (by decide)

#print axioms cap_square
#print axioms cap_cube
end ErdosWoods.Three.Benelux.Search43
