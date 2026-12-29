import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denominators for the cubic approximation

A product of n successive terms of a progression of step three
absorbs the part of n! prime to three. An extra 3^⌊n/2⌋ suffices
for the missing prime, by Legendre's formula.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Cube
open Finset

def step (a n : ℕ) : ℕ := ∏ i ∈ range n, (a+3*i)

theorem step_succ (a n : ℕ) : step a (n+1) = step a n * (a+3*n) :=
  prod_range_succ _ _

theorem step_add (a n m : ℕ) : step a (n+m) = step a n * step (a+3*n) m := by
  unfold step
  rw [prod_range_add]
  simp only [Nat.mul_add,add_assoc]

theorem step_pos {a : ℕ} (ha : 0<a) (n : ℕ) : 0 < step a n :=
  prod_pos fun i _ => by omega

private theorem shift {a m : ℕ} (h : ¬3 ∣ m) : ∃ b : ℕ, a ≡ 3*b [MOD m] := by
  have t : 3 ∣ a ∨ 3 ∣ a+m ∨ 3 ∣ a+2*m := by
    rcases (show m%3=1 ∨ m%3=2 by omega) with u|u <;>
      rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with t|t|t <;> omega
  rcases t with ⟨b,hb⟩|⟨b,hb⟩|⟨b,hb⟩
  · exact ⟨b,hb ▸ Nat.ModEq.refl _⟩
  · exact ⟨b,by rw [←hb];simp [Nat.ModEq]⟩
  exact ⟨b,by rw [←hb];simp [Nat.ModEq]⟩

private theorem step_congr {a b m : ℕ} (h : a ≡ 3*b [MOD m]) (n : ℕ) :
    step a n ≡ 3^n * b.ascFactorial n [MOD m] := by
  induction n with
  | zero => simp [step,Nat.ModEq]
  | succ n ih =>
    rw [step_succ,pow_succ,Nat.ascFactorial_succ,
      show 3^n*3*((b+n)*b.ascFactorial n)=3^n*b.ascFactorial n*(3*b+3*n) by ring]
    exact ih.mul (h.add_right _)

theorem clear_step (a n : ℕ) : n.factorial ∣ 3^(n/2)*step a n := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases three : p=3
  · subst p
    have le := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp hk
    have val := Nat.sub_one_mul_factorization_factorial (n:=n) hp
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : k ≤ n/2)) _
  have h : ¬3 ∣ p^k := fun d =>
    three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow d)).symm
  obtain ⟨b,hb⟩ := shift (a:=a) h
  exact dvd_mul_of_dvd_right (((step_congr hb n).dvd_iff (dvd_refl (p^k))).mpr
    (dvd_mul_of_dvd_right (hk.trans (Nat.factorial_dvd_ascFactorial b n)) _)) _

theorem clear_pair {n k : ℕ} (hk : k ≤ n) (a b : ℕ) :
    (n-k).factorial*k.factorial ∣
      3^(n/2)*step a (n-k)*step b k := by
  have h := Nat.mul_dvd_mul (clear_step a (n-k)) (clear_step b k)
  rw [mul_mul_mul_comm,←pow_add] at h
  rw [mul_assoc]
  exact h.trans (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_refl _))

#print axioms clear_pair
end ErdosWoods.Three.Benelux.Cube
