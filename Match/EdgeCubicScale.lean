import Match.EdgeScale

/-!
# Integer scales for the eleventh-power obstruction

The upper power comparison is used only to obtain 2¹⁷³ s⁵ ≤ X³. The
coefficient 173 covers the 167 bits for the polynomial bounds as well
as the loss of 4³ in replacing U³ by (sX²)³.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 23000

namespace ErdosWoods.Three.Edge.Eleven

variable {u : ℤ} {X s U : ℕ}

theorem fifth_bound (high : 2^22000 ≤ X) (lim : s^67 ≤ 2^2074*X^40) :
    2^173*s^5 ≤ X^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 67 ≠ 0)).mp
  calc
    _ = (2^173)^67 * (s^67)^5 := by ring
    _ ≤ (2^173)^67 * (2^2074*X^40)^5 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left lim _)
    _ = 2^21961 * X^200 := by
      rw [mul_pow (2^2074), ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    _ ≤ X * X^200 := Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 21961 ≤ 22000)).trans high)
    _ = _ := by ring

theorem scale_lower (high : 2^22000 ≤ X) (size : u.natAbs = X)
    (sp : 0 < s) (eq : 2*(U:ℤ) = 2+s*u*(u+1)) (cap : (U:ℤ) ∣ (u-1)^10) :
    2^173 ≤ s := by
  have h : 2*((s:ℤ)+1) ≡ (-(s:ℤ)*(u+2))*(u-1) [ZMOD (U:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-2, by linarith only [eq]⟩
  have q := h.pow 10
  rw [mul_pow _ (u-1)] at q
  have dvd : U ∣ (2*(s+1))^10 := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp
      (q.trans (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right cap _)))
  have xp : 2^3000 ≤ X := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 3000 ≤ 22000)).trans high
  have low := modulus_lower (by omega) size eq
  by_contra! small
  have hd := Nat.le_of_dvd (by positivity) dvd
  have hU := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2
    (show s+1 ≤ 2^173 by omega)) 10
  have cmp : 4*(2*2^173)^10 < 2^3000 := by decide
  have hX : X ≤ s*X^2 := by
    exact (show X ≤ X^2 by nlinarith).trans (Nat.le_mul_of_pos_left _ sp)
  omega

theorem cubic_monomial (high : 2^3000 ≤ X) (lo : 2^173 ≤ s)
    (lim : 2^173*s^5 ≤ X^3) (i j : ℕ) (hi : i ≤ 6) (hj : 5*i+3*j ≤ 39)
    (corner : i ≠ 6 ∨ j < 3) :
    2^173 * X^i * s^j ≤ (s*X^2)^3 := by
  have xp : 0 < X := by omega
  have sp : 0 < s := by omega
  by_cases small : j < 3
  · calc
      _ = X^i * (2^173 * s^j) := by ring
      _ ≤ X^6 * (s * s^2) := Nat.mul_le_mul (Nat.pow_le_pow_right xp hi)
        (Nat.mul_le_mul lo (Nat.pow_le_pow_right sp (by omega)))
      _ = _ := by ring
  let k := j-3
  have ke : j = k+3 := by unfold k; omega
  have deg : 5*i+3*k ≤ 30 := by omega
  have h : 2^173 * X^i * s^k ≤ X^6 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    rw [show (2^173*X^i*s^k)^5 = 2^865 * (s^5)^k * X^(5*i) by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
      rw [Nat.mul_comm i, Nat.mul_comm k]
      ac_rfl]
    by_cases strict : 5*i+3*k < 30
    · have lim' : s^5 ≤ X^3 := (Nat.le_mul_of_pos_left _ (by decide : 0<2^173)).trans lim
      calc
        _ ≤ X * (X^3)^k * X^(5*i) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (le_trans (by decide : 2^865 ≤ 2^3000) high) (Nat.pow_le_pow_left lim' k))
        _ = X^(1 + 3*k + 5*i) := by rw [pow_add,pow_add,pow_one,pow_mul X 3]
        _ ≤ (X^6)^5 := by rw [← pow_mul]; exact Nat.pow_le_pow_right xp (by omega)
    · have hk : 5 ≤ k := by omega
      calc
        _ ≤ (2^173)^k * (s^5)^k * X^(5*i) := by
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_right
          rw [←pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        _ = (2^173*s^5)^k * X^(5*i) := by rw [mul_pow]
        _ ≤ (X^3)^k * X^(5*i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lim k)
        _ ≤ (X^6)^5 := by
          rw [← pow_mul, ← pow_add, ← pow_mul]
          exact Nat.pow_le_pow_right xp (by omega)
  rw [ke, pow_add]
  linarith only [Nat.mul_le_mul_right (s^3) h]

theorem small_monomial (high : 2^3000 ≤ X) (h : s^2 ≤ 2^173 * X)
    (i j : ℕ) (which : i = 2 ∧ j = 10 ∨ i = 1 ∧ j = 12) :
    2^173 * X^i * s^j ≤ (s*X^2)^3 := by
  let k := j-3
  have hj : j = k+3 := by unfold k; omega
  have deg : k+2*i=11 := by omega
  have hd : 2^173*X^i*s^k ≤ X^6 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (2^173)^2 * (s^2)^k * X^(2*i) := by
        rw [mul_pow,mul_pow,←pow_mul X,←pow_mul s,←pow_mul s,Nat.mul_comm i,Nat.mul_comm k]
        ac_rfl
      _ ≤ (2^173)^2 * (2^173*X)^k * X^(2*i) := by gcongr
      _ = 2^(173*(2+k)) * X^11 := by
        rw [mul_pow (2^173), ← mul_assoc, ← pow_add, ← pow_mul, mul_assoc, ← pow_add, deg]
      _ ≤ X * X^11 := Nat.mul_le_mul_right _ (le_trans
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 173*(2+k) ≤ 3000)) high)
      _ = _ := by ring
  rw [hj,pow_add]
  linarith only [Nat.mul_le_mul_right (s^3) hd]

end ErdosWoods.Three.Edge.Eleven
