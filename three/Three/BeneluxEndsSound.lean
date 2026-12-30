import Three.BeneluxEndsScan
import Three.BeneluxEndsTrialPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the finite endpoint test -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Ten

private theorem powers_at {p n i : ℕ} {f : ℕ → Bool} (h : powers f p n=true) (hi : i≤n) :
    f (p^i)=true := by
  induction n with
  | zero => rw [show i=0 by omega,pow_zero];exact h
  | succ n ih =>
    rw [powers,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with e|e
    · rw [e];exact h.1
    exact ih h.2 (by omega)

private theorem scan_at {k n u : ℕ} {f : ℕ → Bool} (pos : 0<n) (hi : n≤32000)
    (h : scan f k n=true) (d : u∣n^9) : f u=true := by
  induction k generalizing n u f with
  | zero =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    have t : u=1 := Nat.dvd_one.mp (by simpa [h.1] using d)
    exact t.symm ▸ h.2
  | succ k ih =>
    by_cases one : n=1
    · have t : u=1 := Nat.dvd_one.mp (by simpa [one] using d)
      simpa [scan,one,t] using h
    let p := trial n 2 178
    let e := times n p 15
    have hp : p.Prime := trial_prime (by omega) hi
    have dn : p^e∣n := times_dvd _ _ _
    have eq := Nat.div_mul_cancel dn
    have pn : 0<n/p^e := Nat.div_pos (Nat.le_of_dvd pos dn) (Nat.pow_pos hp.pos)
    have d' : u∣(n/p^e)^9*p^(9*e) := by
      rw [mul_comm 9 e,pow_mul,←mul_pow,eq]
      exact d
    obtain ⟨a,b,da,db,ab⟩ := Nat.dvd_mul.mp d'
    obtain ⟨i,t,rfl⟩ := (Nat.dvd_prime_pow hp).mp db
    rw [scan,ite_eq_right (by simpa using one)] at h
    have ha := ih pn ((Nat.div_le_self _ _).trans hi) h da
    rw [←ab]
    exact powers_at ha t

private theorem halve {a u q : ℕ} (d : u∣a^9) (even : a%4=2 → 4∣q)
    (s : ℕ) (gap : 2*u=2+s*q) :
    u ∣ (if a%4==2 then a/2 else a)^9 := by
  simp only [beq_iff_eq]
  split
  · rename_i e
    have four := dvd_mul_of_dvd_right (even e) s
    have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣u by omega)).symm
    apply (cp.pow_right 9).dvd_of_dvd_mul_left
    rw [←mul_pow,show 2*(a/2)=a by omega]
    exact d
  exact d

private theorem reject {a q s u : ℕ} (pos : 2≤a) (hi : a≤32000)
    (d : u∣a^9) (even : a%4=2 → 4∣q) (gap : 2*u=2+s*q) (large : 2<q)
    (lo : 1<u) (bound : u<2^71)
    (ok : scan (fun t => t == 1 || (2*t)%q != 2 || decide (2^71≤t)) 4
      (if a%4 == 2 then a/2 else a)=true) : False := by
  have test := scan_at (by split <;> omega) (by split <;> omega) ok (halve d even s gap)
  have rem : 2*u%q=2 := by rw [gap,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt large]
  simp [rem,lo.ne'] at test
  exact bound.not_ge test

theorem reject_row {X s U W : ℕ} (low : 1000≤X) (high : X<32000)
    (l : 2*U=2+s*(X*(X+1))) (r : 2*W=2+s*(X*(X-1)))
    (a : U∣(X-1)^9) (b : W∣(X+1)^9)
    (up : 1<U) (wp : 1<W) (ub : U<2^71) (wb : W<2^71)
    (ok : ∃ right : Bool, row X right=true) : False := by
  obtain ⟨right,ok⟩ := ok
  cases right
  · exact reject (by omega) (by omega) a (fun e => dvd_mul_of_dvd_right (by omega) _)
      l (by nlinarith) up ub ok
  exact reject (by omega) (by omega) b (fun e => dvd_mul_of_dvd_right (by omega) _)
    r (by nlinarith [show X-1≥999 by omega]) wp wb ok

#print axioms reject_row
end ErdosWoods.Three.Benelux.Dividing.Ends.Ten
