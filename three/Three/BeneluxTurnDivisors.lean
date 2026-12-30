import Three.BeneluxFifthDivisors
import Three.BeneluxLastTable

/-!
# Testing a sign change through fourth-power divisors

If u and −k are consecutive remainders, the positive integer
q = 4t² − uk divides both (u−t)⁴ and (k−4t)⁴. We use the smaller
coordinate, which is below 2|t|, to enumerate all possible q.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Turn

open Fifth

def fourth (p : ℕ → Bool) (u : ℕ) : ℕ → Bool
  | 0 => p 1
  | j+1 => dividesAll (fun g => fourth (fun c => p (g*c)) g j) u

theorem fourth_at {p : ℕ → Bool} {u a n : ℕ} (up : 0<u) (dv : a∣u^n)
    (h : fourth p u n=true) : p a=true := by
  induction n generalizing a u p with
  | zero =>
    rw [pow_zero,Nat.dvd_one] at dv
    subst a;exact h
  | succ n ih =>
    let g := a.gcd u
    have gp : 0<g := Nat.gcd_pos_of_pos_right _ up
    have gd : g∣a := Nat.gcd_dvd_left _ _
    have d : a∣g^(n+1) := by
      unfold g
      rw [←Nat.pow_gcd_pow]
      exact Nat.dvd_gcd (dvd_pow_self _ (by omega)) dv
    rw [fourth] at h
    have r := divides_at up (show g∣u from Nat.gcd_dvd_right _ _) h
    obtain ⟨c,hc⟩ := gd
    rw [hc,pow_succ'] at d
    have z := ih gp (Nat.dvd_of_mul_dvd_mul_left gp d) r
    rwa [hc]

def seven (u k : ℤ) : Bool :=
  let A := (-k-4*u-16384)^2/(16777216-u*k)
  let e := ((A+8)*u+32768+k)/16
  let d := ((A+8)*e-8192-u)/16
  let c := ((A+8)*d+2048-e)/16
  Table.back A c d

def probe (L : ℕ) (test : ℤ → ℤ → Bool) (flip : Bool) (u q : ℕ) : Bool :=
  decide (L≤q) || (L-q)%u != 0 ||
    (if flip then test ((L-q)/u:ℕ) u else test u ((L-q)/u:ℕ))

def rows (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => p (2*i+1) && rows p i

theorem rows_at {p : ℕ → Bool} {n u : ℕ} (odd : u%2=1) (lt : u<2*n)
    (h : rows p n=true) : p u=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at h
    by_cases e : u=2*n+1
    · rw [e];exact h.1
    exact ih (by omega) h.2

def sixth (k : ℕ) : Bool := fourth (probe 1048576 Table.six true k) (2048-k) 4
def seventh (u : ℕ) : Bool := fourth (probe 16777216 seven false u) (u+2048) 4
def dual (k : ℕ) : Bool := fourth (probe 16777216 seven true k) (k+8192) 4

end ErdosWoods.Three.Benelux.Dividing.Nine.Turn
