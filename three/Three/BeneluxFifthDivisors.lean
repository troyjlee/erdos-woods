import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisor enumeration for the fifth-degree comparison

The constant term 2u of the square-root approximation is in a short
interval. A divides u², so it suffices to test A = g c with c ∣ g ∣ u.
For each divisor search the two factors are paired at the square root.
-/

set_option autoImplicit false
set_option maxHeartbeats 150000000
set_option maxRecDepth 9000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Fifth

def mainPart (A : ℤ) : ℤ := A^5+8*A^4-32*A^3+256*A^2-2560*A

private def test (u A : ℤ) : Bool :=
  8*A^10 % (A^10+16*A^9-(mainPart A+2*u)^2) != 0

private def checkA (u a : ℕ) : Bool :=
  decide (a<129) || a%8 != 1 || test u a

private def pairs (p : ℕ → Bool) (u : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (u%(i+1) != 0 || (p (i+1) && p (u/(i+1)))) && pairs p u i

private def dividesAll (p : ℕ → Bool) (u : ℕ) : Bool := pairs p u (Nat.sqrt u)

private def checkG (u g : ℕ) : Bool :=
  g%2 == 0 || decide (g<12) || dividesAll (fun c => checkA u (g*c)) g

private def rows : ℕ → Bool
  | 0 => true
  | j+1 => dividesAll (checkG (12950+j)) (12950+j) && rows j

private theorem checked : rows 1551 = true := by decide +kernel

private theorem pair_at {p : ℕ → Bool} {u i N : ℕ} (ip : 0<i) (il : i≤N) (dv : i∣u)
    (h : pairs p u N = true) : p i = true ∧ p (u/i) = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [pairs,Bool.and_eq_true] at h
    by_cases e : i=n+1
    · rw [←e,Nat.mod_eq_zero_of_dvd dv] at h
      simpa using h.1
    exact ih (by omega) h.2

private theorem divides_at {p : ℕ → Bool} {u i : ℕ} (up : 0<u) (dv : i∣u)
    (h : dividesAll p u = true) : p i = true := by
  have ip := Nat.pos_of_dvd_of_pos dv up
  by_cases e : i≤u/i
  · have il : i≤Nat.sqrt u := Nat.le_sqrt.mpr (by
      simpa only [Nat.div_mul_cancel dv] using Nat.mul_le_mul_right i e)
    exact (pair_at ip il dv h).1
  have di := Nat.div_dvd_of_dvd dv
  have il : u/i≤Nat.sqrt u := Nat.le_sqrt.mpr (by
    simpa only [Nat.div_mul_cancel dv] using Nat.mul_le_mul_left (u/i) (by omega : u/i≤i))
  have f := (pair_at (Nat.pos_of_dvd_of_pos di up) il di h).2
  rwa [Nat.div_div_self dv up.ne'] at f

private theorem rows_at {N u : ℕ} (lo : 12950≤u) (le : u<12950+N) (h : rows N = true) :
    dividesAll (checkG u) u = true := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at h
    by_cases e : u=12950+n
    · rw [e];exact h.1
    exact ih (by omega) h.2

private theorem at_square {u a : ℕ} (lo : 12950≤u) (le : u≤14500)
    (ap : 129≤a) (res : a%8=1) (dv : a∣u^2) : test u a = true := by
  let g := a.gcd u
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have d : a∣g^2 := by
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) dv
  have lg : 12≤g := by
    have n := Nat.le_of_dvd (Nat.pow_pos gp) d
    by_contra! bad
    linarith only [ap,n,Nat.pow_le_pow_left (show g≤11 by omega) 2]
  have odd : ¬g%2=0 := by
    intro h
    have := dvd_trans (show 2∣g by omega) gd
    omega
  have f := divides_at (by omega : 0<u) (show g∣u from Nat.gcd_dvd_right _ _)
    (rows_at lo (by omega) checked)
  unfold checkG at f
  rw [show g%2=1 by omega] at f
  simp [lg.not_gt] at f
  obtain ⟨c,hc⟩ := gd
  rw [hc,sq] at d
  have m := divides_at gp (Nat.dvd_of_mul_dvd_mul_left gp d) f
  rw [←hc] at m
  simpa [checkA,ap.not_gt,res] using m

theorem exclusion {A u : ℤ} (lo : 12950≤u) (le : u≤14500)
    (ap : 129≤A) (res : A%8=1) (dv : A∣u^2) :
    ¬ A^10+16*A^9-(mainPart A+2*u)^2 ∣ 8*A^10 := by
  have m : A.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)]
    exact dv
  have t := at_square (by omega : 12950≤u.toNat) (by omega) (by omega) (by omega) m
  rw [Int.toNat_of_nonneg (by omega : 0≤A),Int.toNat_of_nonneg (by omega : 0≤u)] at t
  intro div
  unfold test at t
  rw [Int.emod_eq_zero_of_dvd div] at t
  contradiction

#print axioms exclusion
end ErdosWoods.Three.Benelux.Dividing.Nine.Fifth
