import Three.BeneluxElevenScan
import Three.BeneluxEndsTrialPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the hashed endpoint test -/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing.Ends.Eleven

open Ten (times times_dvd trial_eq_minFac)

private theorem primorial_covers :
    ∀ i : Fin 257, 1<i.val → i.val.gcd primorial ≠ 1 := by decide +kernel

private theorem pick_prime {n : ℕ} (lo : 1<n) (hi : n≤65536) : (pick n).Prime := by
  have hp := Nat.minFac_prime lo.ne'
  have stop : n.minFac < 257 ∨ n.Prime := by
    by_cases h : n.Prime
    · exact .inr h
    left
    by_contra bad
    have a := Nat.minFac_sq_le_self (by omega : 0<n) h
    have b := Nat.pow_le_pow_left (le_of_not_gt bad) 2
    omega
  unfold pick
  split
  · rename_i eq
    rw [beq_iff_eq] at eq
    refine stop.resolve_left (fun small => ?_)
    apply primorial_covers ⟨n.minFac,small⟩ hp.one_lt
    apply Nat.dvd_one.mp
    rw [←eq]
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.minFac_dvd n)) (Nat.gcd_dvd_right _ _)
  rw [trial_eq_minFac (by decide) hp.two_le stop]
  exact hp

private theorem powers_at {p n i : ℕ} {f : ℕ → Bool} (h : powers f p n=true) (hi : i≤n) :
    f (p^i)=true := by
  induction n with
  | zero => rw [show i=0 by omega,pow_zero];exact h
  | succ n ih =>
    rw [powers,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hi with e|e
    · rw [e];exact h.1
    exact ih h.2 (by omega)

/-- Split off a prime power. No maximality assumption on its exponent
is needed, since divisors still split across a product of two factors. -/
private theorem factors {n u : ℕ} (pos : 1<n) (hi : n≤65536) (dvd : u ∣ n^10) :
    let p := pick n
    let e := times n p 16
    0<n/p^e ∧ ∃ a i, a ∣ (n/p^e)^10 ∧ i≤10*e ∧ a*p^i=u := by
  let p := pick n
  let e := times n p 16
  have hp : p.Prime := pick_prime pos hi
  have dn : p^e ∣ n := times_dvd _ _ _
  have pn := Nat.div_pos (Nat.le_of_dvd (by omega : 0<n) dn) (Nat.pow_pos hp.pos)
  have d' : u∣(n/p^e)^10*p^(10*e) := by
    rw [mul_comm 10 e,pow_mul,←mul_pow,Nat.div_mul_cancel dn]
    exact dvd
  obtain ⟨a,b,da,db,ab⟩ := Nat.dvd_mul.mp d'
  obtain ⟨i,t,rfl⟩ := (Nat.dvd_prime_pow hp).mp db
  exact ⟨pn,a,i,da,t,ab⟩

private theorem scan_at {k n u : ℕ} {f : ℕ → Bool} (pos : 0<n) (hi : n≤65536)
    (h : scan f k n=true) (d : u∣n^10) : f u=true := by
  induction k generalizing n u f with
  | zero =>
    simp only [scan,Bool.and_eq_true,beq_iff_eq] at h
    have t : u=1 := Nat.dvd_one.mp (by simpa [h.1] using d)
    exact t.symm ▸ h.2
  | succ k ih =>
    by_cases one : n=1
    · have t : u=1 := Nat.dvd_one.mp (by simpa [one] using d)
      simpa [scan,one,t] using h
    obtain ⟨pn,a,i,da,le,rfl⟩ := factors (by omega) hi d
    rw [scan,ite_eq_right (by simpa using one)] at h
    have ha := ih pn ((Nat.div_le_self _ _).trans hi) h da
    exact powers_at ha le

private theorem marked (p q : ℕ) {k i : ℕ} (h : i<k) :
    (marks p q k).testBit (p^i%q%2053) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [marks,Nat.testBit_or]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|lt
    · simp [Nat.testBit_shiftLeft]
    rw [ih lt]
    rfl

private theorem collision {p q k a i : ℕ} (le : i≤k) (hi : 1<a*p^i)
    (eq : a*p^i%q=1) (test : meets p q k a=true) : False := by
  rw [meets,Bool.and_eq_true] at test
  by_cases iz : i=0
  · simp only [iz,pow_zero,mul_one] at eq hi
    simpa [eq,hi.ne'] using test.1
  have ee : p^k*a%q=p^(k-i)%q := by
    rw [show p^k*a=p^(k-i)*(a*p^i) by
          rw [mul_left_comm,←pow_add,Nat.sub_add_cancel le,mul_comm],
        Nat.mul_mod _ (a*p^i),eq,mul_one,Nat.mod_mod]
  have bit : (marks p q k >>> (p^k*a%q%2053))%2=1 := by
    apply of_decide_eq_true
    rw [←Nat.testBit_zero,Nat.testBit_shiftRight,add_zero,ee]
    exact marked p q (by omega)
  have check := test.2
  rw [bit] at check
  have leaf := powers_at (Bool.or_eq_true_iff.mp check |>.resolve_left (by decide)) le
  simp [mul_comm _ a,eq,hi.ne'] at leaf

private theorem halve {a u q : ℕ} (d : u∣a^10) (even : a%4=2 → 4∣q)
    (s : ℕ) (gap : 2*u=2+s*q) :
    u ∣ (if a%4==2 then a/2 else a)^10 := by
  simp only [beq_iff_eq]
  split
  · rename_i e
    have four := dvd_mul_of_dvd_right (even e) s
    have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣u by omega)).symm
    apply (cp.pow_right 10).dvd_of_dvd_mul_left
    rw [←mul_pow,show 2*(a/2)=a by omega]
    exact d
  exact d

private theorem reject {a q s u : ℕ} (pos : 4≤a) (hi : a≤65536)
    (d : u∣a^10) (even : a%4=2 → 4∣q) (gap : 2*u=2+s*q) (large : 4≤q)
    (two : 2∣q) (lo : 1<u)
    (ok : split (q/2) (if a%4 == 2 then a/2 else a)=true) : False := by
  have rem : u%(q/2)=1 := by
    obtain ⟨v,rfl⟩ := two
    rw [show 2*v/2=v by omega,show u=1+s*v by linarith only [gap],
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  have hd := halve d even s gap
  obtain ⟨pn,b,i,db,le,eq⟩ := factors (by split <;> omega) (by split <;> omega) hd
  have hit := scan_at pn ((Nat.div_le_self _ _).trans (by split <;> omega)) ok db
  exact collision le (eq.symm ▸ lo) (eq.symm ▸ rem) hit

theorem reject_row {X s U W : ℕ} (low : 1000≤X) (high : X<65536)
    (l : 2*U=2+s*(X*(X+1))) (r : 2*W=2+s*(X*(X-1)))
    (a : U∣(X-1)^10) (b : W∣(X+1)^10) (up : 1<U) (wp : 1<W)
    (ok : ∃ right : Bool, row X right=true) : False := by
  obtain ⟨right,ok⟩ := ok
  cases right
  · refine reject (by omega) (by omega) a (fun e => dvd_mul_of_dvd_right (by omega) _)
      l (by nlinarith) ?_ up ok
    rcases (show 2∣X ∨ 2∣X+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right h _
  refine reject (by omega) (by omega) b (fun e => dvd_mul_of_dvd_right (by omega) _)
    r (by nlinarith [show X-1≥999 by omega]) ?_ wp ok
  rcases (show 2∣X ∨ 2∣X-1 by omega) with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right h _

#print axioms reject_row
end ErdosWoods.Three.Benelux.Dividing.Ends.Eleven
