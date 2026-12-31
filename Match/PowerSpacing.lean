import Match.JointMultiplier

/-!
# Exact orders forced by a large divisor of a neighbouring term

Write a=NB for a neighbour of the term with quotient w^j. If a proper
root z of this quotient is 1 modulo N, expansion of z^h to first order
gives a congruence for 2h(z−1)/N. Its size rules out N ≥ 3sB.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.PowerSpacing
open private factor_period from Three.BeneluxConcentratedOrderSplit

private theorem linear_power (u k : ℕ) : k*u+1 ≤ (u+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right (u+1) ih)
    nlinarith [Nat.zero_le (k*u*u)]

private theorem small {s N B u z h a b : ℕ} (lo : 1155≤s) (np : 0<N) (bp : 0<B)
    (form : a=N*B) (two : b≤2*a) (hz : z=N*u+1) (hh : 2≤h)
    (eq : 2*z^h=2+s*a*b) : 2*u*h<s*B := by
  have ap : 0<a := by rw [form];positivity
  have sp : 0<s := by omega
  have zp : 0<z := by omega
  have ku := linear_power (N*u) (h/2)
  rw [←hz] at ku
  have lin : 2*u*h*N ≤ 6*z^(h/2) := by
    calc
      2*u*h*N = 2*h*(N*u) := by ring
      _ ≤ 6*(h/2)*(N*u) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 6*z^(h/2) := by rw [mul_assoc];omega
  have bound : z^h≤2*s*a^2 := by
    have v := Nat.mul_le_mul_left (s*a) two
    have p : 0<s*a^2 := by positivity
    linarith only [v,p,eq]
  apply Nat.lt_of_mul_lt_mul_right (a:=N)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  calc
    (2*u*h*N)^2 ≤ (6*z^(h/2))^2 := Nat.pow_le_pow_left lin _
    _ = 36*z^(h/2*2) := by rw [mul_pow,pow_mul];rfl
    _ ≤ 36*z^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zp (by omega))
    _ ≤ 36*(2*s*a^2) := Nat.mul_le_mul_left _ bound
    _ = 72*(s*a^2) := by ring
    _ < s*(s*a^2) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (s*B*N)^2 := by rw [form];ring

private theorem separate {N a b C t : ℕ} (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (d : N∣a) (sm : t<C) (mo : t ≡ C*b [MOD N]) (large : 3*C≤N) : False := by
  have zero : C*a ≡ 0 [MOD N] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right d _)
  have plus (δ : ℕ) (c : δ=1 ∨ δ=2) (e : b=a+δ) : False := by
    rw [e,mul_add] at mo
    have v : t ≡ C*δ [MOD N] := by simpa using mo.trans (zero.add_right _)
    rcases c with rfl|rfl <;> simp only [mul_one,mul_two] at v <;>
      have := v.eq_of_lt_of_lt (by omega) (by omega) <;> omega
  have minus (δ : ℕ) (c : δ=1 ∨ δ=2) (e : b+δ=a) : False := by
    have v := mo.add_right (C*δ)
    rw [←mul_add,e] at v
    have f := v.trans zero
    rcases c with rfl|rfl <;> simp only [mul_one,mul_two] at f <;>
      have := f.eq_of_lt_of_lt (by omega) (by omega) <;> omega
  rcases side with e|e|e|e
  · exact plus 1 (by simp) e
  · exact plus 2 (by simp) e
  · exact minus 1 (by simp) e
  · exact minus 2 (by simp) e

theorem no_root {s N B z h a b : ℕ} (lo : 1155≤s) (np : 0<N) (bp : 0<B)
    (form : a=N*B) (two : b≤2*a) (side : b=a+1 ∨ b=a+2 ∨ b+1=a ∨ b+2=a)
    (zp : 1<z) (hh : 2≤h) (eq : 2*z^h=2+s*a*b) (d : N∣z-1)
    (large : 3*s*B≤N) : False := by
  obtain ⟨t,et,mt⟩ := factor_period zp h
  have m := (mt.of_dvd d).symm
  obtain ⟨u,hu⟩ := d
  have sm := small lo np bp form two (show z=N*u+1 by omega) hh eq
  have eu : 2*u*t=s*B*b := by
    apply Nat.eq_of_mul_eq_mul_left np
    rw [et,hu,form] at eq
    linarith only [eq]
  have mo := m.mul_left (2*u)
  rw [eu] at mo
  exact separate side ⟨B,form⟩ sm mo (by rwa [←mul_assoc])

end ErdosWoods.Three.PowerSpacing
