import Three.BeneluxScoreResidue

/-!
# Endpoint periods for a split multiplier

If two coprime factors A, B of s+1 have powers equal to 1 modulo s,
the exponents have a common divisor at least four. Indeed the inverse
of the smaller factor is strictly between 1 and s and cannot equal
any of 1, A or A².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared

private theorem smaller_period {A B s d : ℕ} (a : 1 < A) (lt : A < B) (cp : A.Coprime B)
    (eq : s+1 = A*B) (pos : 0 < d) (hd : A^d ≡ 1 [MOD s]) : 4 ≤ d := by
  by_contra! small
  have sq : A^2 < s := by nlinarith [Nat.mul_le_mul_left A lt]
  have bl : B < s := by nlinarith [Nat.mul_le_mul_right B a]
  have el : A^(d-1) < s :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : d-1 ≤ 2)) sq
  have inv : A*B ≡ 1 [MOD s] := by rw [← eq]; exact Nat.modEq_iff_dvd' (by omega : 1 ≤ s+1) |>.mpr (by simp) |>.symm
  have e := inv.mul_left (A^(d-1))
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel pos, mul_one] at e
  have f := e.symm.trans (hd.mul_right B)
  rw [one_mul] at f
  change A^(d-1) % s = B % s at f
  rw [Nat.mod_eq_of_lt el,Nat.mod_eq_of_lt bl] at f
  have ne : d-1 ≠ 0 := by intro h; rw [h,pow_zero] at f; omega
  exact (by omega : A ≠ 1) (cp.eq_one_of_dvd (f ▸ dvd_pow_self A ne))

private theorem transfer_period {A B s k l : ℕ} (a : 1 < A)
    (eq : s+1 = A*B) (h : A^k ≡ 1 [MOD s]) (t : B^l ≡ 1 [MOD s]) :
    A^(k.gcd l) ≡ 1 [MOD s] := by
  have inv : A*B ≡ 1 [MOD s] := by rw [← eq]; exact Nat.modEq_iff_dvd' (by omega : 1 ≤ s+1) |>.mpr (by simp) |>.symm
  have e := inv.pow l
  rw [mul_pow,one_pow] at e
  have f := (t.mul_left (A^l)).symm.trans e
  rw [mul_one] at f
  have hp (n : ℕ) : 1 ≤ A^n := Nat.pow_pos (by omega)
  have div := Nat.dvd_gcd ((Nat.modEq_iff_dvd' (hp k)).mp h.symm)
    ((Nat.modEq_iff_dvd' (hp l)).mp f.symm)
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at div
  exact ((Nat.modEq_iff_dvd' (hp _)).mpr div).symm

theorem split_period {A B s k l : ℕ} (a : 1 < A) (b : 1 < B) (cp : A.Coprime B)
    (eq : s+1 = A*B) (pos : 0 < k) (h : A^k ≡ 1 [MOD s]) (t : B^l ≡ 1 [MOD s]) :
    4 ≤ k.gcd l := by
  have hp := Nat.gcd_pos_of_pos_left l pos
  rcases lt_trichotomy A B with lt|e|lt
  · exact smaller_period a lt cp eq hp (transfer_period a eq h t)
  · exact False.elim ((by omega : A ≠ 1) (cp.eq_one_of_dvd e.dvd))
  · rw [Nat.gcd_comm] at hp ⊢
    rw [mul_comm] at eq
    exact smaller_period b lt cp.symm eq hp (transfer_period b eq t h)

private theorem power_step (b n : ℕ) :
    b^(n+1)+(n+1)*b^n ≤ (b+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ (b^(n+1)+(n+1)*b^n)*(b+1) := by
        rw [pow_succ b (n+1),pow_succ b n]
        nlinarith [Nat.zero_le ((n+1)*b^n)]
      _ ≤ _ := by rw [pow_succ (b+1) (n+1)]; exact Nat.mul_le_mul_right _ ih

/-- A fifth or higher common power forces a multiplier of at least cubic size. -/
theorem power_spacing_le {a b d s X : ℕ} (hd : 5 ≤ d) (hx : 0 < X) (hs : 0 < s)
    (hb : 0 < b) (ord : b^d < a^d) (diff : a^d ≤ b^d + X*s) (lo : X^2*s ≤ 4*b^d) :
    3125*X^3 ≤ 256*s := by
  have lt : b < a := by
    by_contra! ge
    have h := Nat.pow_le_pow_left ge d
    exact ord.not_ge h
  have aux := (power_step b (d-1)).trans (Nat.pow_le_pow_left lt _)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at aux
  have step : 5*b^(d-1) ≤ X*s := (Nat.mul_le_mul_right _ hd).trans (by omega)
  have le : (b^d)^4 ≤ (b^(d-1))^5 := by
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right hb (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X^5*s^4 by positivity)
  calc
    _ = 3125 * (X^2*s)^4 := by ring
    _ ≤ 3125 * (4*b^d)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 4)
    _ = 256 * 3125 * (b^d)^4 := by ring
    _ ≤ 256 * 3125 * (b^(d-1))^5 := Nat.mul_le_mul_left _ le
    _ = 256 * (5*b^(d-1))^5 := by ring
    _ ≤ 256 * (X*s)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step 5)
    _ = _ := by ring

theorem power_spacing {a b d s X : ℕ} (hd : 5 ≤ d) (hx : 0 < X) (hs : 0 < s)
    (hb : 0 < b) (diff : a^d = b^d + X*s) (lo : X^2*s ≤ 4*b^d) :
    3125*X^3 ≤ 256*s := by
  have h := Nat.mul_pos hx hs
  exact power_spacing_le hd hx hs hb (by omega : b^d < a^d) diff.le lo

end ErdosWoods.Three.Benelux.Shared
