import Init

/-!
# A finite test for the smaller center divided by a known prime power

Put X=Pz, u=X², M=D P⁸. From M ∣ V and δV+N=(N+δ)u,
one gets N ≡ δu(1+u)(1+u²) mod M whenever M divides u⁵.
If 0 < N < M this determines N. We test the further divisibility
δV ∣ δD N⁴. The equality N=δu would give V=X⁴, already excluded.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

def clear (P M D δ H z : Nat) : Bool :=
  let u := Nat.pow (Nat.mul P z) 2
  let n := Nat.mod (Nat.mul (Nat.mul (Nat.mul δ u) (Nat.succ u)) (Nat.succ (Nat.pow u 2))) M
  bif Nat.ble H n then true else
    Nat.beq n 0 || Nat.beq n (Nat.mul δ u) ||
      !Nat.beq (Nat.mod (Nat.mul (Nat.mul δ D) (Nat.pow n 4))
        (Nat.sub (Nat.mul (Nat.add n δ) u) n)) 0

theorem hit {P M D δ H z N : Nat}
    (np : 0<N) (sm : N<H) (ne : N≠δ*(P*z)^2)
    (r : (δ*(P*z)^2*((P*z)^2+1)*(((P*z)^2)^2+1))%M=N)
    (d : (N+δ)*(P*z)^2-N ∣ δ*D*N^4) : clear P M D δ H z=false := by
  let u := (P*z)^2
  let a := δ*u*(u+1)*(u^2+1)%M
  have e : a=N := r
  change (bif Nat.ble H a then true else
    Nat.beq a 0 || Nat.beq a (δ*u) ||
    !Nat.beq ((δ*D*a^4)%((a+δ)*u-a)) 0) = false
  have hi : Nat.ble H N=false := by
    rw [Bool.eq_false_iff,Ne,Nat.ble_eq]
    exact Nat.not_le_of_gt sm
  have nz : Nat.beq N 0=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];omega
  have neq : Nat.beq N (δ*u)=false := by rw [Bool.eq_false_iff,Ne,Nat.beq_eq];exact ne
  rw [e,hi,nz,neq,Nat.mod_eq_zero_of_dvd d]
  rfl

/-- Check a dyadic interval in blocks of 32. -/
def scan (f : Nat → Bool) (stride base : Nat) : Nat → Bool
  | 0 =>
    f base &&
    f (Nat.add base (Nat.mul stride 1)) &&
    f (Nat.add base (Nat.mul stride 2)) &&
    f (Nat.add base (Nat.mul stride 3)) &&
    f (Nat.add base (Nat.mul stride 4)) &&
    f (Nat.add base (Nat.mul stride 5)) &&
    f (Nat.add base (Nat.mul stride 6)) &&
    f (Nat.add base (Nat.mul stride 7)) &&
    f (Nat.add base (Nat.mul stride 8)) &&
    f (Nat.add base (Nat.mul stride 9)) &&
    f (Nat.add base (Nat.mul stride 10)) &&
    f (Nat.add base (Nat.mul stride 11)) &&
    f (Nat.add base (Nat.mul stride 12)) &&
    f (Nat.add base (Nat.mul stride 13)) &&
    f (Nat.add base (Nat.mul stride 14)) &&
    f (Nat.add base (Nat.mul stride 15)) &&
    f (Nat.add base (Nat.mul stride 16)) &&
    f (Nat.add base (Nat.mul stride 17)) &&
    f (Nat.add base (Nat.mul stride 18)) &&
    f (Nat.add base (Nat.mul stride 19)) &&
    f (Nat.add base (Nat.mul stride 20)) &&
    f (Nat.add base (Nat.mul stride 21)) &&
    f (Nat.add base (Nat.mul stride 22)) &&
    f (Nat.add base (Nat.mul stride 23)) &&
    f (Nat.add base (Nat.mul stride 24)) &&
    f (Nat.add base (Nat.mul stride 25)) &&
    f (Nat.add base (Nat.mul stride 26)) &&
    f (Nat.add base (Nat.mul stride 27)) &&
    f (Nat.add base (Nat.mul stride 28)) &&
    f (Nat.add base (Nat.mul stride 29)) &&
    f (Nat.add base (Nat.mul stride 30)) &&
    f (Nat.add base (Nat.mul stride 31))
  | k+1 => scan f stride base k &&
    scan f stride (Nat.add base (Nat.mul stride (Nat.pow 2 (Nat.add k 5)))) k

theorem cover {f : Nat → Bool} {n stride base k i : Nat} (s : scan f stride base k = true)
    (ix : n = base + stride*i) (hi : i < 2^(k+5)) : f n = true := by
  induction k generalizing base i with
  | zero =>
    rw [scan] at s
    simp only [Bool.and_eq_true, and_assoc] at s
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
      h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31⟩ := s
    have split : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
        i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨
        i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
        i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 := by omega
    rcases split with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [ix]
    all_goals assumption
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at s
    rw [show k+1+5 = (k+5)+1 by omega, Nat.pow_succ] at hi
    by_cases h : i < 2^(k+5)
    · exact ih s.1 ix h
    · apply ih (base := base + stride*2^(k+5)) (i := i-2^(k+5)) s.2 _ (by omega)
      rw [ix, Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]

theorem join {f : Nat → Bool} {stride base k : Nat} (a : scan f stride base k = true)
    (b : scan f stride (base + stride*2^(k+5)) k = true) : scan f stride base (k+1) = true := by
  rw [scan, Bool.and_eq_true]
  exact ⟨a,b⟩

theorem at_center {f : Nat → Bool} {k z : Nat}
    (test : scan f 1 1 k = true) (pos : 0<z) (le : z≤2^(k+5)) : f z = true :=
  cover (i:=z-1) test (by omega) (by omega)

end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
